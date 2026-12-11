(in-package "SV")
(include-book "source-head-service-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-probe-cut"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-head-physical-control-expressions*
  (let ((controls (caddr *s03-head-schedule-equations*)))
    (append (take 4 controls) (list (nth 5 controls)))))
(defconst *s03-head-physical-control-locals* (svexlist-vars *s03-head-physical-control-expressions*))
(defconst *s03-head-physical-control-inputs* (s03-head-cursor-input-paths *s03-head-physical-control-locals*))
(defconst *s03-head-physical-control-outputs*
  '(("core" . "live") ("core" . "slow") ("core" . "final_age") ("core" . "store") "score_index"))

(local (defthm s03-observed-head-control-cut-is-exact
  (s03-pre-probe-cut-p *s03-head-physical-control-locals* *s03-head-physical-control-inputs*
                       *s03-head-physical-control-outputs* *s03-head-physical-control-expressions*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))
  :rule-classes nil))

(defthm stories260k-fit03-physical-head-controls-follow-the-extracted-live-and-retirement-equations
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (equal (s03-measured-paths *s03-head-physical-control-outputs* pre)
           (svexlist-eval *s03-head-physical-control-expressions*
             (pairlis$ *s03-head-physical-control-locals* (s03-measured-paths *s03-head-physical-control-inputs* pre)))))
  :hints (("Goal"
           :use (s03-observed-head-control-cut-is-exact
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-head-physical-control-locals*) (inputs *s03-head-physical-control-inputs*)
                            (outputs *s03-head-physical-control-outputs*) (expressions *s03-head-physical-control-expressions*)))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)

(assert-event
 (equal *s03-head-physical-control-locals*
        '("age" "busy" "cancel" "fault" "final_age" "ii" "live" "op" "rst_n" "slow")))

(local (fgl::def-fgl-thm s03-fast-head-control-contacts-fix-the-retirement-signals
  (implies (and (unsigned-byte-p 3 age) (unsigned-byte-p 9 row) (unsigned-byte-p 4 op)
                (or (equal op 0) (equal op 6))
                (bitp live-upper) (bitp live-lower) (bitp slow-upper) (bitp slow-lower)
                (bitp retire-upper) (bitp retire-lower))
    (let* ((live (4vec live-upper live-lower)) (slow (4vec slow-upper slow-lower))
           (retire (4vec retire-upper retire-lower))
           (inputs (pairlis$ *s03-head-physical-control-locals* (list age 1 0 0 retire row live op 1 slow)))
           (output (svexlist-eval *s03-head-physical-control-expressions* inputs)))
      (implies (equal (take 3 output) (list live slow retire))
        (let ((store (if (equal age 7) 1 0)))
          (equal output (list 1 0 store store row))))))
  :rule-classes nil))

(local (defthmd s03-the-measured-head-feedback-is-the-prefix-of-the-measured-outputs
  (implies (equal (s03-measured-paths *s03-head-physical-control-inputs* pre)
                  (list age 1 0 0 retire row live op 1 slow))
    (equal (take 3 (s03-measured-paths *s03-head-physical-control-outputs* pre))
           (list live slow retire)))
  :hints (("Goal" :in-theory (enable s03-measured-paths take)))))

(local (defthm s03-take-preserves-symbolic-equality
  (implies (equal x y) (equal (take 3 x) (take 3 y)))
  :rule-classes nil))

(defthm stories260k-fit03-physical-live-head-instructions-retire-on-the-eighth-clock
  (let* ((pre (mv-nth 1 (s03-work-edge env)))
         (live (4vec live-upper live-lower)) (slow (4vec slow-upper slow-lower))
         (retire (4vec retire-upper retire-lower)))
    (implies (and (unsigned-byte-p 3 age) (unsigned-byte-p 9 row) (unsigned-byte-p 4 op)
                  (or (equal op 0) (equal op 6))
                  (bitp live-upper) (bitp live-lower) (bitp slow-upper) (bitp slow-lower)
                  (bitp retire-upper) (bitp retire-lower)
                  (equal (s03-measured-paths *s03-head-physical-control-inputs* pre)
                         (list age 1 0 0 retire row live op 1 slow)))
      (let ((store (if (equal age 7) 1 0)))
        (equal (s03-measured-paths *s03-head-physical-control-outputs* pre) (list 1 0 store store row)))))
  :hints (("Goal"
           :use (stories260k-fit03-physical-head-controls-follow-the-extracted-live-and-retirement-equations
                 s03-fast-head-control-contacts-fix-the-retirement-signals
                 (:instance s03-the-measured-head-feedback-is-the-prefix-of-the-measured-outputs
                            (pre (mv-nth 1 (s03-work-edge env)))
                            (retire (4vec retire-upper retire-lower))
                            (live (4vec live-upper live-lower)) (slow (4vec slow-upper slow-lower)))
                 (:instance s03-take-preserves-symbolic-equality
                            (x (s03-measured-paths *s03-head-physical-control-outputs* (mv-nth 1 (s03-work-edge env))))
                            (y (svexlist-eval *s03-head-physical-control-expressions*
                                 (pairlis$ *s03-head-physical-control-locals*
                                   (list age 1 0 0 (4vec retire-upper retire-lower)
                                         row (4vec live-upper live-lower) op 1 (4vec slow-upper slow-lower)))))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
