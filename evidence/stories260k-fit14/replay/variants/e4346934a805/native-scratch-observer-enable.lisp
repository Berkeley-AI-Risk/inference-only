; The stored-word proof and the effect observer use the same physical read enable.
(in-package "SV")

(include-book "native-scratch-observer-payload" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-ordinary-scratch-read-enables-are-single-physical-pins
   (implies (assoc-eq bank acl2::*s14-scratch-layout*)
     (stringp (nth 2 (s14-native-scratch-row bank))))
   :hints (("Goal"
     :in-theory (union-theories
       '(s14-native-scratch-row assoc-equal nth car-cons cdr-cons
         (:e car) (:e cdr) (:e consp) (:e equal) (:e nth) (:e stringp))
       (theory 'minimal-theory))))))

(local
 (defthmd s14-ordinary-scratch-observer-high-means-the-raw-pin-is-high
   (implies (and (svex-env-p env) (stringp wire) (equal (s14-probe-bit wire env) 1))
     (equal (svex-env-lookup wire env) 1))
   :hints (("Goal" :cases ((hons-assoc-equal wire env))
     :in-theory (enable s14-probe-bit hons-get svex-env-lookup svar-fix bitp)))))

(defthmd s14-observed-ordinary-scratch-read-enable-is-the-physical-capture-enable
  (let* ((pre (s14-public-native-pre prior 1 rx))
         (wire (nth 2 (s14-native-scratch-row bank))))
    (implies (assoc-eq bank acl2::*s14-scratch-layout*)
      (iff (equal (s14-probe-bit wire pre) 1)
           (equal (s14-scratch-sampled-read-enable bank prior rx) 1))))
  :hints (("Goal"
    :use (s14-ordinary-scratch-read-enables-are-single-physical-pins
          (:instance s14-effect-actual-before-after-environments (rst 1))
          (:instance s14-ordinary-scratch-observer-high-means-the-raw-pin-is-high
             (wire (nth 2 (s14-native-scratch-row bank)))
             (env (s14-public-native-pre prior 1 rx)))
          (:instance s14-reset-contact-is-real-probe-when-known
             (wire (nth 2 (s14-native-scratch-row bank)))
             (snapshot (s14-public-native-pre prior 1 rx))))
    :in-theory (union-theories '(s14-scratch-sampled-read-enable s14-public-native-pre
                s14-native-observed-rise s14-half-clock-has-pair-shape
                s14-reset-contact bitp mv-nth (:e mv-nth) car-cons cdr-cons
                (:e equal) (:e zp) (:e binary-+))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
