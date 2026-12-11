(in-package "SV")
(include-book "source-core-normalization"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-head-decode-keys* '("op" "block_first" "block_last" "ni" "nj" "nk" "use_w10"))
(defconst *s03-head-cursor-fields* '(("busy" 1) ("pc" 8) ("age" 7) ("ii" 10) ("jj" 10) ("kk" 10)))
(defconst *s03-head-score-control-keys* '("live" "slow" "final_age" "store" "score_write" "score_index"))

(defun s03-extract-head-schedule (state moddb aliases)
  (declare (xargs :mode :program :stobjs (state moddb aliases)))
  (b* (((mv err drivers & state moddb aliases)
        (s03-flatten-source-core *s03-source-loadconfig* state moddb aliases))
       ((when err) (mv err nil state moddb aliases))
       (cursor (strip-cars *s03-head-cursor-fields*))
       (keys (append *s03-head-decode-keys* cursor *s03-head-score-control-keys*))
       ((unless (subsetp-equal keys (svex-alist-keys drivers)))
        (mv :missing-head-driver nil state moddb aliases))
       (data (with-fast-alist drivers
               (list (strip-cdrs (svex-alist-extract *s03-head-decode-keys* drivers))
                     (strip-cdrs (svex-alist-extract cursor drivers))
                     (strip-cdrs (svex-alist-extract *s03-head-score-control-keys* drivers))))))
    (mv nil data state moddb aliases)))

(defun s03-head-schedule-event (state)
  (declare (xargs :mode :program :stobjs state))
  (with-local-stobj moddb
    (mv-let (err data state moddb)
      (with-local-stobj aliases
        (mv-let (err data state moddb aliases) (s03-extract-head-schedule state moddb aliases)
          (mv err data state moddb)))
      (if err (er soft 's03-head-schedule-event "Could not load the source head schedule: ~x0" err)
        (value `(defconst *s03-head-schedule-equations* ',data))))))

(make-event (s03-head-schedule-event state))

(defun s03-head-decoded-fields (pc)
  (svexlist-eval (car *s03-head-schedule-equations*) (list (cons "pc" pc))))

(defthm stories260k-fit03-source-head-decodes-the-clear-and-tied-mac-loops
  (and (equal (s03-head-decoded-fields 98) '(0 98 1 512 1 1 0))
       (equal (s03-head-decoded-fields 99) '(6 99 1 512 64 1 1)))
  :rule-classes nil)

(defun s03-head-observed-controls (pc age ii jj)
  (let* ((dec (s03-head-decoded-fields pc))
         (inputs (list (cons "pc" pc) (cons "age" age) (cons "ii" ii) (cons "jj" jj)
                       (cons "rst_n" 1) (cons "cancel" 0) (cons "busy" 1) (cons "fault" 0)
                       (cons "op" (car dec))))
         (equations (caddr *s03-head-schedule-equations*))
         (live (svex-eval (nth 0 equations) inputs))
         (slow (svex-eval (nth 1 equations) inputs))
         (retire (svex-eval (nth 2 equations) (acons "slow" slow inputs)))
         (store (svex-eval (nth 3 equations) (acons "live" live (acons "final_age" retire inputs))))
         (score-write (svex-eval (nth 4 equations) (acons "store" store inputs)))
         (score-index (svex-eval (nth 5 equations) inputs)))
    (list live slow retire store score-write score-index)))

(defun s03-source-head-cursor-step (pc age ii jj)
  (let* ((dec (s03-head-decoded-fields pc))
         (obs (s03-head-observed-controls pc age ii jj))
         (inputs (list (cons "clk" 1) (s14-old-pin "clk" 0)
                       (s14-old-pin "rst_n" 1) (s14-old-pin "cancel" 0) (s14-old-pin "start" 0)
                       (s14-old-pin "busy" 1) (s14-old-pin "pc" pc) (s14-old-pin "age" age)
                       (s14-old-pin "ii" ii) (s14-old-pin "jj" jj) (s14-old-pin "kk" 0)
                       (s14-old-pin "live" (car obs)) (s14-old-pin "final_age" (nth 2 obs))
                       (s14-old-pin "bad_issue" 0) (s14-old-pin "bad_result" 0)
                       (s14-old-pin "block_first" (nth 1 dec)) (s14-old-pin "block_last" (nth 2 dec))
                       (s14-old-pin "ni" (nth 3 dec)) (s14-old-pin "nj" (nth 4 dec)) (s14-old-pin "nk" (nth 5 dec)))))
    (svexlist-eval (cadr *s03-head-schedule-equations*) inputs)))

(defun s03-head-clock-agrees-p (pc age ii jj)
  (let* ((retire (if (equal age 7) 1 0))
         (row-end (or (equal pc 98) (equal jj 63)))
         (observed (s03-head-observed-controls pc age ii jj))
         (next (s03-source-head-cursor-step pc age ii jj)))
    (and (equal observed (list 1 0 retire retire (if (and (equal pc 99) (equal age 7) row-end) 1 0) ii))
         (equal next
                (cond ((< age 7) (list 1 pc (1+ age) ii jj 0))
                      ((not row-end) (list 1 99 0 ii (1+ jj) 0))
                      ((< ii 511) (list 1 pc 0 (1+ ii) 0 0))
                      (t (list (if (equal pc 98) 1 0) 99 0 0 0 0)))))))

(local (fgl::def-fgl-thm s03-logit-clear-clock-agrees
  (implies (and (unsigned-byte-p 3 age) (unsigned-byte-p 9 ii))
           (s03-head-clock-agrees-p 98 age ii 0))
  :rule-classes nil))

(local (fgl::def-fgl-thm s03-tied-mac-clock-agrees
  (implies (and (unsigned-byte-p 3 age) (unsigned-byte-p 9 ii) (unsigned-byte-p 6 jj))
           (s03-head-clock-agrees-p 99 age ii jj))
  :rule-classes nil))

(defthm stories260k-fit03-extracted-head-clock-advances-the-logit-coordinate-and-score-strobe
  (implies (and (or (equal pc 98) (equal pc 99)) (unsigned-byte-p 3 age)
                (unsigned-byte-p 9 ii) (unsigned-byte-p 6 jj)
                (or (equal pc 99) (equal jj 0)))
           (s03-head-clock-agrees-p pc age ii jj))
  :hints (("Goal" :use (s03-logit-clear-clock-agrees s03-tied-mac-clock-agrees)
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
