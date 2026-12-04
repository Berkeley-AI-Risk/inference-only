; Interpret the captured physical response with the fitted observer's signedness.
(in-package "SV")

(include-book "native-joint-scratch-operand" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-observer-payload" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local
 (defthmd s14-ordinary-scratch-layout-declares-a-positive-value-width
   (implies (assoc-eq bank acl2::*s14-scratch-layout*)
     (posp (cadddr (assoc-eq bank acl2::*s14-scratch-layout*))))
   :hints (("Goal"
     :in-theory (union-theories '(assoc-equal posp car-cons cdr-cons
              (:e car) (:e cdr) (:e consp) (:e equal) (:e <))
          (theory 'minimal-theory))))))

(local
 (defthmd s14-scratch-loghead-for-a-declared-width-is-a-natural
   (implies (natp width) (natp (loghead width value)))
   :hints (("Goal"
     :use ((:instance bitops::unsigned-byte-p-of-loghead
               (bitops::size width) (bitops::size1 width) (bitops::i value)))
     :in-theory (e/d (unsigned-byte-p) (loghead bitops::unsigned-byte-p-of-loghead))))))

(local
 (defthmd s14-scratch-encoding-round-trips-at-the-fitted-lane-width
   (implies (and (posp width)
                 (if unsignedp (unsigned-byte-p width value) (signed-byte-p width value)))
     (equal (if unsignedp (loghead width value) (logext width (loghead width value)))
            value))
   :hints (("Goal" :cases (unsignedp)
     :use ((:instance bitops::cancel-loghead-under-logext (bitops::m width) (bitops::n width)
              (bitops::x value)))
     :in-theory (e/d (acl2::loghead-identity acl2::logext-identity)
                  (loghead logext bitops::cancel-loghead-under-logext))))))

(defthmd s14-reached-enabled-initialized-ordinary-scratch-observer-reports-the-original-value
  (let* ((rx (cadr pins))
         (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))
         (bank (car arg)) (row (assoc-eq bank acl2::*s14-scratch-layout*))
         (lane (s14-native-scratch-row bank))
         (addr (s14-scratch-instruction-address arg prior rx))
         (value (acl2::tp-read addr ram rom tape))
         (width (cadddr row)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (s14-joint-service-sample-ready pins rom prior ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  row (member-equal arg (cddr (s14-scratch-board-instruction prior rx)))
                  (equal (s14-scratch-sampled-read-enable bank prior rx) 1)
                  (member-equal (s14-flat-address addr) defined)
                  (s14-scratch-defined-words-agree bank prior ram defined rom tape)
                  (if (equal (nth 8 lane) 0)
                      (unsigned-byte-p width value)
                    (signed-byte-p width value)))
      (equal (s14-lane-word lane nil (s14-public-native-post prior 1 rx)) value)))
  :hints (("Goal"
    :use (s14-a-reached-enabled-defined-ordinary-scratch-fetch-returns-the-original-operand
          (:instance s14-ordinary-scratch-layout-declares-a-positive-value-width (bank (car arg)))
          (:instance s14-known-fitted-scratch-read-word-is-exactly-the-physical-observer-payload
             (bank (car arg)) (rx (cadr pins)))
          (:instance s14-scratch-loghead-for-a-declared-width-is-a-natural
             (width (cadddr (assoc-eq (car arg) acl2::*s14-scratch-layout*)))
             (value (acl2::tp-read (s14-scratch-instruction-address arg prior (cadr pins))
                         (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref))))
          (:instance s14-scratch-encoding-round-trips-at-the-fitted-lane-width
             (width (cadddr (assoc-eq (car arg) acl2::*s14-scratch-layout*)))
             (unsignedp (equal (nth 8 (s14-native-scratch-row (car arg))) 0))
             (value (acl2::tp-read (s14-scratch-instruction-address arg prior (cadr pins))
                         (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref)))))
    :in-theory (union-theories '(s14-joint-service-sample-ready posp natp (:e equal))
                     (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
