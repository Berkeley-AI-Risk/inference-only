(in-package "SV")
(include-book "source-core-comparison"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "centaur/sv/svex/env-ops" :dir :system)

(defun s03-flatten-source-core (config state moddb aliases)
  (declare (xargs :mode :program :stobjs (state moddb aliases)))
  (b* (((mv (vl::vl-loadresult sources) state) (vl::vl-load config))
       ((mv err board & bad)
        (vl::vl-design->sv-design "stories260k_board" sources.design (vl::make-vl-simpconfig)))
       ((when (or err (vl::vl-design->mods bad)))
        (mv (list :elaboration err) nil nil state moddb aliases))
       (mods (design->modalist board))
       (top (cdr (assoc-equal (design->top board) mods)))
       (boundary (s03-source-child "chip" top mods))
       (service (s03-source-child "service" boundary mods))
       (core (cdr (assoc-equal "core" (module->insts service))))
       ((unless (equal core "stories260k_core"))
        (mv :wrong-core-instance nil nil state moddb aliases))
       ((mv err comb next constraints moddb aliases)
        (svex-design-flatten-and-normalize (change-design board :top core)))
       ((when (or err constraints))
        (mv (list :compilation err constraints) nil nil state moddb aliases)))
    (mv nil comb next state moddb aliases)))

(defun s03-svex-alist-differences (left right)
  (if (endp left) nil
    (if (and (consp (car left))
             (not (equal (cdar left) (svex-lookup (caar left) right))))
        (cons (caar left) (s03-svex-alist-differences (cdr left) right))
      (s03-svex-alist-differences (cdr left) right))))

(defconst *s03-core-controller-cut* '("busy" "pc" "pos" "ell"))
(defconst *s03-fit03-local-output-keys* '("score" "score_index" "score_write"))
(defconst *s03-fit14-local-output-keys* '("done" "winner"))

(defun s03-canonical-core-alist (equations)
  (let ((keys (set::mergesort (svex-alist-keys equations))))
    (with-fast-alist equations (svex-alist-extract keys equations))))

(defun s03-compare-flattened-cores (state moddb aliases)
  (declare (xargs :mode :program :stobjs (state moddb aliases)))
  (b* (((mv err sampled-comb sampled-next state moddb aliases)
        (s03-flatten-source-core *s03-source-loadconfig* state moddb aliases))
       ((when err) (mv err nil state moddb aliases))
       ((mv err greedy-comb greedy-next state moddb aliases)
        (s03-flatten-source-core *s03-fit14-loadconfig* state moddb aliases))
       ((when err) (mv err nil state moddb aliases))
       ((unless (and (no-duplicatesp-equal (svex-alist-keys sampled-next))
                     (no-duplicatesp-equal (svex-alist-keys greedy-next))
                     (no-duplicatesp-equal (svex-alist-keys sampled-comb))
                     (no-duplicatesp-equal (svex-alist-keys greedy-comb))))
        (mv :non-unique-compiled-core-keys nil state moddb aliases))
       (sampled-comb-diff (with-fast-alist greedy-comb (s03-svex-alist-differences sampled-comb greedy-comb)))
       (greedy-comb-diff (with-fast-alist sampled-comb (s03-svex-alist-differences greedy-comb sampled-comb)))
       (sampled-next-diff (with-fast-alist greedy-next (s03-svex-alist-differences sampled-next greedy-next)))
       (greedy-next-diff (with-fast-alist sampled-next (s03-svex-alist-differences greedy-next sampled-next)))
       (sampled-shared (svex-alist-removekeys
                        (append *s03-core-controller-cut* *s03-fit03-local-output-keys*)
                        sampled-comb))
       (greedy-shared (svex-alist-removekeys
                       (append *s03-core-controller-cut* *s03-fit14-local-output-keys*)
                       greedy-comb))
       (same-driver-cut (equal (s03-canonical-core-alist sampled-shared)
                               (s03-canonical-core-alist greedy-shared)))
       (same-delays (equal (s03-canonical-core-alist sampled-next)
                           (s03-canonical-core-alist greedy-next)))
       (unused-outputs (not (intersectp-equal
                             (append *s03-fit03-local-output-keys* *s03-fit14-local-output-keys*)
                             (svex-alist-vars sampled-shared))))
       (- (cw "Fit03 normalized core differences: driver keys ~x0, delay keys ~x1.~%"
              sampled-comb-diff sampled-next-diff))
       (- (cw "Fit14 normalized core differences: driver keys ~x0, delay keys ~x1.~%"
              greedy-comb-diff greedy-next-diff)))
    (mv nil (list sampled-comb-diff greedy-comb-diff sampled-next-diff greedy-next-diff
                  same-driver-cut same-delays unused-outputs)
        state moddb aliases)))

(defun s03-flattened-core-event (state)
  (declare (xargs :mode :program :stobjs state))
  (with-local-stobj moddb
    (mv-let (err result state moddb)
      (with-local-stobj aliases
        (mv-let (err result state moddb aliases) (s03-compare-flattened-cores state moddb aliases)
          (mv err result state moddb)))
      (if err (er soft 's03-flattened-core-event "Source core comparison failed: ~x0" err)
        (value `(defconst *s03-flattened-core-differences* ',result))))))

(make-event (s03-flattened-core-event state))

(defthm stories260k-fit03-source-normalized-core-delta-has-only-the-controller-cut-and-ports
  (and (set-equiv (first *s03-flattened-core-differences*)
                  '("busy" "pc" "pos" "ell" "score" "score_index" "score_write"))
       (set-equiv (second *s03-flattened-core-differences*)
                  '("busy" "pc" "pos" "ell" "done" "winner"))
       (equal (third *s03-flattened-core-differences*) nil)
       (equal (fourth *s03-flattened-core-differences*) nil))
  :rule-classes nil)

(defthm stories260k-fit03-source-normalized-core-agrees-with-fit14-at-the-controller-cut
  (equal (nthcdr 4 *s03-flattened-core-differences*) '(t t t))
  :rule-classes nil)
