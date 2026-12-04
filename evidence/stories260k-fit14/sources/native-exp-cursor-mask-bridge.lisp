(in-package "SV")
(include-book "native-exp-actual-latch-types" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))

(defun s14-exp-mask-rows-covered-p (needed supplied)
  (if (endp needed) t
    (and (equal (logand (cdar needed) (svar-boolmasks-lookup (caar needed) supplied))
                (cdar needed))
         (s14-exp-mask-rows-covered-p (cdr needed) supplied))))

(local (defthmd s14-exp-known-bits-survive-narrowing-the-mask
  (implies (and (equal (logand needed supplied) needed)
                (4vec-boolmaskp word supplied))
    (4vec-boolmaskp word needed))
  :hints (("Goal" :in-theory (enable 4vec-boolmaskp))
          (bitops::logbitp-reasoning))))

(defthmd s14-exp-covered-rows-pass-the-fitted-mask-checker
  (implies (and (s14-exp-mask-rows-covered-p needed supplied)
                (svex-env-boolmasks-ok env supplied))
    (svex-env-check-boolmasks needed env))
  :hints (("Goal" :induct (svex-env-check-boolmasks needed env)
    :in-theory (e/d (s14-exp-mask-rows-covered-p svex-env-check-boolmasks)
                    (svar-boolmasks-lookup)))
   ("Subgoal *1/2"
    :use ((:instance svex-env-boolmasks-ok-necc (boolmasks supplied) (v (caar needed)))
          (:instance s14-exp-known-bits-survive-narrowing-the-mask
             (needed (cdar needed)) (supplied (svar-boolmasks-lookup (caar needed) supplied))
             (word (svex-env-lookup (caar needed) env)))))))

(defthmd s14-exp-covered-mask-rows-supply-a-known-environment
  (implies (and (svar-boolmasks-p needed)
                (s14-exp-mask-rows-covered-p needed supplied)
                (svex-env-boolmasks-ok env supplied))
    (svex-env-boolmasks-ok env needed))
  :hints (("Goal"
    :use (s14-exp-covered-rows-pass-the-fitted-mask-checker
          (:instance svex-env-check-boolmasks-correct (boolmasks needed)))
    :in-theory (theory 'minimal-theory)
    :do-not-induct t)))

(defun s14-exp-cursor-lane-masks (lanes)
  (if (zp lanes) nil
    (let ((lane (1- lanes)))
      (acons (s14-exp-disabled-lane-register lane "bp_reg_sync")
             (if (equal lane 7) 7 15)
             (s14-exp-cursor-lane-masks lane)))))

(defconst *s14-exp-cursor-lane-masks* (s14-exp-cursor-lane-masks 8))
(defconst *s14-exp-cursor-supplied-masks*
  (append *s14-exp-cursor-lane-masks* *s14-native-cursor-small-mask*))

(local (defun s14-exp-cursor-missing-bits (required supplied)
  (if (endp required) nil
    (let* ((key (caar required))
           (missing (logand (cdar required) (lognot (svar-boolmasks-lookup key supplied)))))
      (if (equal missing 0)
          (s14-exp-cursor-missing-bits (cdr required) supplied)
        (acons key missing (s14-exp-cursor-missing-bits (cdr required) supplied)))))))

(local (defun s14-exp-cursor-mask-union (words acc)
  (if (zp words) acc
    (s14-exp-cursor-mask-union (1- words)
      (s14-cursor-merge-mask-lists (m5d-vg-mask (1- words)) acc)))))

(local (defun s14-exp-all-cursor-words-covered-p (words)
  (if (zp words) t
    (and (s14-exp-mask-rows-covered-p (m5d-vg-mask (1- words)) *s14-exp-cursor-supplied-masks*)
         (svar-boolmasks-p (m5d-vg-mask (1- words)))
         (s14-exp-all-cursor-words-covered-p (1- words))))))

(assert-event
 (let ((missing (s14-exp-cursor-missing-bits
                  (s14-exp-cursor-mask-union 10 nil) *s14-native-cursor-small-mask*)))
   (and (equal (len missing) 8)
        (s14-exp-mask-rows-covered-p missing *s14-exp-cursor-lane-masks*)
        (s14-exp-mask-rows-covered-p *s14-exp-cursor-lane-masks* missing)
        (s14-exp-all-cursor-words-covered-p 10))))

(local (defthmd s14-exp-ten-cursor-indices-are-covered
  (implies (member-equal i '(0 1 2 3 4 5 6 7 8 9))
    (and (s14-exp-mask-rows-covered-p (m5d-vg-mask i) *s14-exp-cursor-supplied-masks*)
         (svar-boolmasks-p (m5d-vg-mask i))))
  :hints (("Goal"
    :in-theory (union-theories '(member-equal (:e equal) car-cons cdr-cons
       (:e m5d-vg-mask) (:e s14-exp-mask-rows-covered-p) (:e svar-boolmasks-p))
      (theory 'minimal-theory))
    :do-not-induct t))))

(local (defthmd s14-exp-covered-cursor-index-has-known-inputs
  (implies (and (member-equal i '(0 1 2 3 4 5 6 7 8 9))
                (svex-env-boolmasks-ok env *s14-exp-cursor-supplied-masks*))
    (svex-env-boolmasks-ok env (m5d-vg-mask i)))
  :hints (("Goal"
    :use (s14-exp-ten-cursor-indices-are-covered
          (:instance s14-exp-covered-mask-rows-supply-a-known-environment
             (needed (m5d-vg-mask i)) (supplied *s14-exp-cursor-supplied-masks*)))
    :in-theory (theory 'minimal-theory)
    :do-not-induct t))))

(defthmd s14-reduced-cursor-and-exp-lane-masks-supply-all-ten-full-demands
  (implies (and (s14-native-cursor-small-mask-known env)
                (svex-env-boolmasks-ok env *s14-exp-cursor-lane-masks*))
    (m5d-vg-known-words env))
  :hints (("Goal"
    :use ((:instance s14-known-bits-cover-the-combined-mask-list
                     (front *s14-exp-cursor-lane-masks*) (back *s14-native-cursor-small-mask*))
          (:instance s14-exp-covered-cursor-index-has-known-inputs (i 0))
          (:instance s14-exp-covered-cursor-index-has-known-inputs (i 1))
          (:instance s14-exp-covered-cursor-index-has-known-inputs (i 2))
          (:instance s14-exp-covered-cursor-index-has-known-inputs (i 3))
          (:instance s14-exp-covered-cursor-index-has-known-inputs (i 4))
          (:instance s14-exp-covered-cursor-index-has-known-inputs (i 5))
          (:instance s14-exp-covered-cursor-index-has-known-inputs (i 6))
          (:instance s14-exp-covered-cursor-index-has-known-inputs (i 7))
          (:instance s14-exp-covered-cursor-index-has-known-inputs (i 8))
          (:instance s14-exp-covered-cursor-index-has-known-inputs (i 9)))
    :in-theory (union-theories '(m5d-vg-known-words s14-native-cursor-small-mask-known
        (:e member-equal) (:e binary-append)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-sampled-native-base-keeps-an-unshadowed-delayed-exp-key
  (implies (and (svar-p key)
                (not (equal key "service_rst_n"))
                (not (equal key "uart_rx_d"))
                (not (svex-env-boundp key (cadddr (s14-machine-tables)))))
    (equal (svex-env-lookup key (s14-public-native-base rst rx prior))
           (svex-env-lookup key prior)))
  :hints (("Goal"
    :in-theory (e/d (s14-public-native-base s14-public-base-env
                     svex-env-boundp svex-env-lookup svex-env-lookup-of-append)
                    (s14-machine-tables (:e s14-machine-tables))))))

(defthmd s14-sampled-native-base-reads-the-physical-exp-latch-word
  (implies (and (natp lane) (< lane 8))
    (equal (svex-env-lookup (s14-exp-disabled-lane-register lane "bp_reg_sync")
                            (s14-public-native-base rst rx prior))
           (svex-env-lookup (s14-exp-disabled-lane-register lane "bp_reg_sync") prior)))
  :hints (("Goal" :cases ((equal lane 0) (equal lane 1) (equal lane 2) (equal lane 3)
                           (equal lane 4) (equal lane 5) (equal lane 6) (equal lane 7))
    :use ((:instance s14-sampled-native-base-keeps-an-unshadowed-delayed-exp-key
                     (key (s14-exp-disabled-lane-register lane "bp_reg_sync"))))
    :in-theory (union-theories '(natp (:e s14-exp-disabled-lane-register) (:e s14-machine-tables)
        (:e svex-env-boundp) (:e svar-p) (:e equal) (:e car) (:e cdr))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthmd s14-known-fitted-exp-lanes-pass-the-sampled-mask-checker
  (implies (and (natp lanes) (<= lanes 8) (s14-native-exp-latches-binary-p lanes prior))
    (svex-env-check-boolmasks (s14-exp-cursor-lane-masks lanes)
                            (s14-public-native-base rst rx prior)))
  :hints (("Goal" :induct (s14-exp-cursor-lane-masks lanes)
    :in-theory (e/d (s14-exp-cursor-lane-masks s14-native-exp-latches-binary-p svex-env-check-boolmasks)
                    (s14-exp-disabled-lane-register s14-exp-latch-word s14-public-native-base
                     s14-machine-tables (:e s14-machine-tables))))
   ("Subgoal *1/2"
    :use ((:instance s14-sampled-native-base-reads-the-physical-exp-latch-word (lane (1- lanes)))
          (:instance s14-binary-exp-latch-justifies-the-real-low-nibble-mask
                     (lane (1- lanes)) (sequential prior))
          (:instance s14-exp-known-bits-survive-narrowing-the-mask (needed 7) (supplied 15)
                     (word (svex-env-lookup (s14-exp-disabled-lane-register (1- lanes) "bp_reg_sync")
                                            prior))))))))

(defthmd s14-known-physical-exp-latches-supply-the-sampled-cursor-lane-masks
  (implies (s14-native-exp-latches-binary-p 8 prior)
    (svex-env-boolmasks-ok (s14-public-native-base rst rx prior) *s14-exp-cursor-lane-masks*))
  :hints (("Goal"
    :use ((:instance s14-known-fitted-exp-lanes-pass-the-sampled-mask-checker (lanes 8))
          (:instance svex-env-check-boolmasks-correct (boolmasks *s14-exp-cursor-lane-masks*)
                     (env (s14-public-native-base rst rx prior))))
    :in-theory (union-theories '((:e natp) (:e <) (:e not) (:e svar-boolmasks-p) (:e s14-exp-cursor-lane-masks)) (theory 'minimal-theory))
    :do-not-induct t)))

(defthmd s14-full-arithmetic-cursor-demand-follows-from-sampled-control-and-physical-exp-latches
  (let ((base (s14-public-native-base rst rx prior)))
    (implies (and (s14-native-cursor-small-mask-known base)
                  (s14-native-exp-latches-binary-p 8 prior))
      (m5d-vg-known-words base)))
  :hints (("Goal"
    :use (s14-known-physical-exp-latches-supply-the-sampled-cursor-lane-masks
          (:instance s14-reduced-cursor-and-exp-lane-masks-supply-all-ten-full-demands
                     (env (s14-public-native-base rst rx prior))))
    :in-theory (theory 'minimal-theory)
    :do-not-induct t)))
