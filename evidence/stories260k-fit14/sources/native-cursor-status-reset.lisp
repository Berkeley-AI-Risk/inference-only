(in-package "SV")
(include-book "native-cursor-reduced-masks" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-known-controls-sample" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defun s14-cursor-additional-status-masks (rows)
  (if (endp rows) nil
    (b* ((key (caar rows))
         (already (ifix (cdr (assoc-equal key *s14-native-public-known-input-masks*))))
         (mask (logand (cdar rows) (lognot already))))
      (if (equal mask 0)
          (s14-cursor-additional-status-masks (cdr rows))
        (acons key mask (s14-cursor-additional-status-masks (cdr rows)))))))

(defconst *s14-cursor-additional-status-masks*
  (s14-cursor-additional-status-masks *s14-native-cursor-small-mask*))

(defconst *s14-cursor-reset-status-masks*
  (remove-assoc-equal (s14-public-register-key '("core" . "endpoint_select_q"))
                      *s14-cursor-additional-status-masks*))

(assert-event
 (and (equal (len *s14-cursor-additional-status-masks*) 25)
      (equal (len *s14-cursor-reset-status-masks*) 24)
      (equal (cdr (assoc-equal (s14-public-register-key '("core" . "endpoint_select_q"))
                                *s14-cursor-additional-status-masks*))
             1)))

(local
 (defthmd s14-cursor-reset-minimum-establishes-the-twenty-four-clocked-bits
   (implies (bitp rx)
     (svex-env-check-boolmasks *s14-cursor-reset-status-masks* (s14-reset-state-minimum rx)))
   :hints (("Goal"
     :in-theory (union-theories '(bitp (:e svex-env-check-boolmasks)
                    (:e s14-reset-state-minimum)) (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-twenty-four-extra-fitted-status-bits-are-known-after-every-reset
  (implies (bitp rx)
    (svex-env-check-boolmasks *s14-cursor-reset-status-masks* (s14-reset-state-actual prior rx)))
  :hints (("Goal"
    :use ((:instance s14-qualified-reset-state-is-above-computed-minimum (old prior))
          s14-cursor-reset-minimum-establishes-the-twenty-four-clocked-bits
          (:instance s14-known-control-word-masks-survive-environment-refinement
               (lower (s14-reset-state-minimum rx))
               (actual (s14-reset-state-actual prior rx)) (masks *s14-cursor-reset-status-masks*)))
    :in-theory (theory 'minimal-theory) :do-not-induct t)))
