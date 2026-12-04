(in-package "SV")
(include-book "routed-kv-read-schedule" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "routed-kv-selector-reset" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-control-reset-entry" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (acl2::set-slow-alist-action nil))

(defthmd s14-legal-public-sampled-edge-preserves-kv-depth-bits
  (implies (and (bitp rst) (bitp rx) (s14-kv-depth-bits-known prior)
                (implies (equal rst 1) (s14-native-legal-control-statep prior)))
    (s14-kv-depth-bits-known (s14-public-native-high prior rst rx)))
  :hints (("Goal" :cases ((equal rst 1))
    :use (s14-kv-depth-bits-remain-known-on-a-reset-edge
          s14-kv-depth-bits-remain-known-on-released-edges
          (:instance s14-typed-native-control-registers-supply-every-owner-input-mask (rst 1)))
    :in-theory (union-theories '(s14-fitted-owner-inputs-known s14-native-legal-control-statep bitp)
                              (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

; Each sample is the original qualified reset and RX pair, and each released
; pre-state satisfies the public control invariant used by the service proof.
(defun s14-kv-public-sample-history-p (samples prior)
  (if (endp samples)
      t
    (let ((rst (caar samples)) (rx (cadar samples)))
      (and (bitp rst) (bitp rx)
           (implies (equal rst 1) (s14-native-legal-control-statep prior))
           (s14-kv-public-sample-history-p
             (cdr samples) (s14-public-native-high prior rst rx))))))

(defun s14-kv-depth-bits-known-through-history (samples prior)
  (and (s14-kv-depth-bits-known prior)
       (if (endp samples)
           t
         (s14-kv-depth-bits-known-through-history
           (cdr samples) (s14-public-native-high prior (caar samples) (cadar samples))))))

(local
 (defthmd s14-kv-depth-bits-known-at-each-legal-sample
   (implies (and (s14-kv-depth-bits-known prior)
                 (s14-kv-public-sample-history-p samples prior))
     (s14-kv-depth-bits-known-through-history samples prior))
   :hints (("Goal" :induct (s14-kv-public-sample-history-p samples prior)
     :in-theory (union-theories '(s14-kv-public-sample-history-p s14-kv-depth-bits-known-through-history
              (:induction s14-kv-public-sample-history-p) bitp
              s14-legal-public-sampled-edge-preserves-kv-depth-bits)
         (theory 'minimal-theory))))))

(defthmd s14-kv-depth-bits-known-at-every-legal-prefix-from-compulsory-reset
  (let ((initial (s14-public-native-high (s14-native-cold powerup) 0 reset-rx)))
    (implies (and (bitp reset-rx) (s14-kv-public-sample-history-p samples initial))
      (s14-kv-depth-bits-known-through-history samples initial)))
  :hints (("Goal"
    :use ((:instance s14-kv-depth-bits-are-known-after-compulsory-reset (rx reset-rx))
          (:instance s14-kv-depth-bits-known-at-each-legal-sample
                     (prior (s14-public-native-high (s14-native-cold powerup) 0 reset-rx))))
    :in-theory (theory 'minimal-theory) :do-not-induct t)))

(local
 (defun s14-kv-read-mask-covered-p (need known)
   (if (endp need)
       t
     (and (svar-p (caar need)) (integerp (cdar need))
          (equal (logandc2 (cdar need) (svar-boolmasks-lookup (caar need) known)) 0)
          (s14-kv-read-mask-covered-p (cdr need) known)))))

(local
 (defthmd s14-kv-binary-mask-remains-known-on-a-submask
   (implies (and (integerp small) (integerp wide)
                 (equal (logandc2 small wide) 0) (4vec-boolmaskp word wide))
     (4vec-boolmaskp word small))
   :hints (("Goal" :in-theory (enable 4vec-boolmaskp)) (bitops::logbitp-reasoning))))

(local
 (defthmd s14-kv-known-inputs-cover-each-required-submask
   (implies (and (svex-env-boolmasks-ok env known)
                 (s14-kv-read-mask-covered-p need known))
     (svex-env-check-boolmasks need env))
   :hints (("Goal" :induct (s14-kv-read-mask-covered-p need known)
     :in-theory (e/d (s14-kv-read-mask-covered-p svex-env-check-boolmasks)
                    (svex-env-boolmasks-ok 4vec-boolmaskp svex-env-lookup svar-boolmasks-lookup)))
           ("Subgoal *1/2"
            :use ((:instance svex-env-boolmasks-ok-necc (boolmasks known) (v (caar need)))
                  (:instance s14-kv-binary-mask-remains-known-on-a-submask
                   (small (cdar need)) (wide (svar-boolmasks-lookup (caar need) known))
                   (word (svex-env-lookup (caar need) env))))))))

(local
 (defthmd s14-kv-read-mask-inherits-known-bits
   (implies (and (svar-boolmasks-p need)
                 (s14-kv-read-mask-covered-p need known)
                 (svex-env-boolmasks-ok env known))
     (svex-env-boolmasks-ok env need))
   :hints (("Goal"
     :use (s14-kv-known-inputs-cover-each-required-submask
           (:instance svex-env-check-boolmasks-correct (boolmasks need)))
     :in-theory (theory 'minimal-theory) :do-not-induct t))))

(defund s14-kv-shared-running-controls-known (prior rx)
  (svex-env-boolmasks-ok (s14-public-native-base 1 rx prior)
                        (m5d-vg-mask 0)))

(defthmd s14-checked-cursor-masks-supply-the-shared-kv-running-premise
  (implies (m5d-vg-known-words (s14-public-native-base 1 rx prior))
    (s14-kv-shared-running-controls-known prior rx))
  :hints (("Goal" :in-theory
    (union-theories '(m5d-vg-known-words s14-kv-shared-running-controls-known)
                    (theory 'minimal-theory)))))

(local
 (defthmd s14-kv-fit14-read-masks-are-covered
   (let ((run (m5d-rkv-check-mask nil 0 :run))
         (enable (m5d-rkv-check-mask v bank :enable))
         (location (m5d-rkv-check-mask v 0 :location))
         (original-address (m5d-rkv-check-mask v 0 :original-address))
         (selector (m5d-rkv-check-mask v 0 :selector)))
     (implies (and (booleanp v) (bitp bank))
       (and (svar-boolmasks-p run) (s14-kv-read-mask-covered-p run (m5d-vg-mask 0))
            (svar-boolmasks-p enable) (s14-kv-read-mask-covered-p enable *s14-fitted-completion-inputs*)
            (svar-boolmasks-p location) (s14-kv-read-mask-covered-p location *s14-fitted-completion-inputs*)
            (svar-boolmasks-p original-address)
            (s14-kv-read-mask-covered-p original-address *s14-fitted-completion-inputs*)
            (svar-boolmasks-p selector)
            (s14-kv-read-mask-covered-p selector (s14-kv-public-plus-selector-mask v)))))
   :hints (("Goal" :cases ((equal v t) (equal bank 0))
     :in-theory (union-theories '(booleanp bitp (:e equal) (:e m5d-rkv-check-mask)
                   (:e m5d-vg-mask) (:e s14-kv-public-plus-selector-mask)
                   (:e s14-kv-read-mask-covered-p) (:e svar-boolmasks-p))
                  (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-public-state-and-kv-depth-bits-type-the-actual-fitted-read
  (let ((env (s14-public-native-base 1 rx prior)))
    (implies (and (booleanp v) (bitp bank)
                  (s14-native-legal-control-statep prior)
                  (s14-kv-depth-bits-known prior)
                  (s14-kv-shared-running-controls-known prior rx))
      (and (m5d-rkv-read-typing v bank prior rx)
           (svex-env-boolmasks-ok env (m5d-rkv-check-mask v 0 :original-address)))))
  :hints (("Goal" :cases ((equal v t))
    :use (s14-kv-fit14-read-masks-are-covered
          (:instance s14-typed-native-control-registers-supply-every-owner-input-mask (rst 1))
          (:instance s14-kv-read-mask-inherits-known-bits
            (env (s14-public-native-base 1 rx prior))
            (need (m5d-rkv-check-mask nil 0 :run))
            (known (m5d-vg-mask 0)))
          (:instance s14-kv-read-mask-inherits-known-bits
            (env (s14-public-native-base 1 rx prior))
            (need (m5d-rkv-check-mask v bank :enable))
            (known *s14-fitted-completion-inputs*))
          (:instance s14-kv-read-mask-inherits-known-bits
            (env (s14-public-native-base 1 rx prior))
            (need (m5d-rkv-check-mask v 0 :location))
            (known *s14-fitted-completion-inputs*))
          (:instance s14-kv-read-mask-inherits-known-bits
            (env (s14-public-native-base 1 rx prior))
            (need (m5d-rkv-check-mask v 0 :original-address))
            (known *s14-fitted-completion-inputs*))
          (:instance s14-kv-public-bits-and-old-selector-type-the-augmented-mask
            (env (s14-public-native-base 1 rx prior)))
          (:instance s14-kv-read-mask-inherits-known-bits
            (env (s14-public-native-base 1 rx prior))
            (need (m5d-rkv-check-mask v 0 :selector))
            (known (s14-kv-public-plus-selector-mask v))))
    :in-theory (union-theories '(m5d-rkv-read-typing s14-kv-shared-running-controls-known
              s14-fitted-owner-inputs-known s14-native-legal-control-statep
              s14-kv-depth-bits-known s14-kv-selector-known-in-the-sampled-base
              booleanp (:e bitp) (:e equal))
          (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
