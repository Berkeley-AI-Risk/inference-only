(in-package "SV")
(include-book "native-uart-owner-fields" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reset-contact-bridge" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (acl2::set-slow-alist-action nil))

(defund s14-effect-post-contact (wire)
 (s14-public-rising-form (svex-lookup wire (caddr (s14-machine-tables)))
                         (car (s14-machine-tables)) (cadddr (s14-machine-tables))))
(defthmd s14-effect-real-post-contact-from-the-true-rising-clock
 (implies (and (bitp rst) (bitp rx) (svex-lookup wire (caddr (s14-machine-tables))))
   (equal (svex-env-lookup wire (s14-public-native-post prior rst rx))
          (svex-eval (s14-effect-post-contact wire) (s14-public-native-base rst rx prior))))
 :hints (("Goal" :use ((:instance s14-public-rising-form-meaning
     (rhs (svex-lookup wire (caddr (s14-machine-tables))))
     (seq (car (s14-machine-tables))) (params (cadddr (s14-machine-tables)))))
    :in-theory (union-theories '(s14-effect-post-contact s14-public-native-base s14-public-base-env
           s14-public-native-post s14-native-observed-rise s14-native-half-clock
           svex-env-lookup-of-svex-alist-eval s14-public-static-params-are-an-env
           car-cons cdr-cons mv-nth (:e mv-nth) (:e zp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defund s14-effect-idle-or-clear-term ()
 (svex-call '? (list (s14-public-bit-difference (s14-public-pre-contact "chip/service/busy_Z") 0)
                (svex-call '? (list (s14-public-bit-difference (s14-public-pre-contact "chip/service/n216_7") 0) 0 1))
                1)))
(local (defthmd s14-effect-eval-bit-select
 (implies (bitp (svex-eval test env))
   (equal (svex-eval (svex-call '? (list test yes no)) env)
          (if (eql (svex-eval test env) 1) (svex-eval yes env) (svex-eval no env))))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply 4vec-? 3vec-? bitp) ())))))
(defthmd s14-effect-actual-stopped-engine-selects-the-quiescent-term
 (equal (svex-eval (s14-effect-idle-or-clear-term) env)
   (if (or (eql (svex-eval (s14-public-pre-contact "chip/service/busy_Z") env) 0)
           (eql (svex-eval (s14-public-pre-contact "chip/service/n216_7") env) 0)) 1 0))
 :hints (("Goal" :use (s14-public-bit-difference-means-unequal
      (:instance s14-effect-eval-bit-select
       (test (s14-public-bit-difference (s14-public-pre-contact "chip/service/busy_Z") 0))
       (yes (svex-call '? (list (s14-public-bit-difference (s14-public-pre-contact "chip/service/n216_7") 0) 0 1)))
       (no 1)))
     :in-theory (union-theories '(s14-effect-idle-or-clear-term s14-effect-eval-bit-select
        s14-public-bit-difference-means-unequal svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
        (:e bitp)) (theory 'minimal-theory)) :do-not-induct t)))
(defund s14-effect-physical-engine-stopped (prior rst rx)
 (let ((pre (s14-public-native-pre prior rst rx)))
   (or (eql (svex-env-lookup "chip/service/busy_Z" pre) 0)
       (eql (svex-env-lookup "chip/service/n216_7" pre) 0))))
(defthmd s14-effect-actual-idle-or-clear-selects-every-engine-clock-inhibit
 (equal (svex-eval (s14-effect-idle-or-clear-term) (s14-public-native-base rst rx prior))
        (if (s14-effect-physical-engine-stopped prior rst rx) 1 0))
 :hints (("Goal" :use ((:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation
         (wire "chip/service/busy_Z")) (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation
         (wire "chip/service/n216_7")))
    :in-theory (union-theories '(s14-effect-actual-stopped-engine-selects-the-quiescent-term
         s14-effect-physical-engine-stopped (:e s14-machine-tables) (:e svex-lookup) (:e car) (:e cdr))
          (theory 'minimal-theory)) :do-not-induct t)))

; No issue port or terminal alias may clock on an idle or cancelling edge.
; Slow engines may already be busy on entry to CLEAR.  Their observed
; event is a 0->1 busy transition, so separately certify that such a rise is absent.
(defun s14-effect-gated-engine-probe (wire old-slow)
 (let ((expected (if old-slow
      (svex-call '? (list (s14-public-bit-difference (s14-public-pre-contact wire) 0)
                     0 (s14-effect-post-contact wire)))
      (s14-public-pre-contact wire))))
   (svex-call '? (list (s14-effect-idle-or-clear-term) expected 0))))
(defconst *s14-effect-engine-pre-probes*
 (remove-duplicates-equal
    (append (s14-reset-named-fields '(:fast :general :trained) acl2::*s14-native-event-control*)
            (s14-strobe-probes-in-order *s14-physical-strobe-fields*))))
(defconst *s14-effect-engine-slow-probes*
 (s14-reset-named-fields '(:divider :root) acl2::*s14-native-event-control*))
(defun s14-effect-compute-idle-issue-proofs (wires old-slow)
 (declare (xargs :mode :program))
 (if (endp wires) nil
    (let* ((wire (car wires)) (term (s14-effect-gated-engine-probe wire old-slow))
           (diff (s14-public-bit-difference term 0)))
     (acons wire (s14-public-proof-for-difference diff *s14-fitted-completion-inputs*)
             (s14-effect-compute-idle-issue-proofs (cdr wires) old-slow)))))
(defun s14-effect-all-native-issue-certificates-p (proofs slow)
 (if (endp proofs) t
  (and (s14-snapshot-verified-proof (s14-public-bit-difference (s14-effect-gated-engine-probe (caar proofs) slow) 0)
            *s14-fitted-completion-inputs* (cdar proofs))
       (s14-effect-all-native-issue-certificates-p (cdr proofs) slow))))
(make-event (value `(defconst *s14-effect-pre-issue-certificates*
        ',(s14-effect-compute-idle-issue-proofs *s14-effect-engine-pre-probes* nil))))
(make-event (value `(defconst *s14-effect-slow-issue-certificates*
        ',(s14-effect-compute-idle-issue-proofs *s14-effect-engine-slow-probes* t))))
(assert-event (and (equal (strip-cars *s14-effect-pre-issue-certificates*) *s14-effect-engine-pre-probes*)
       (equal (strip-cars *s14-effect-slow-issue-certificates*) *s14-effect-engine-slow-probes*)
       (s14-effect-all-native-issue-certificates-p *s14-effect-pre-issue-certificates* nil)
       (s14-effect-all-native-issue-certificates-p *s14-effect-slow-issue-certificates* t)))
