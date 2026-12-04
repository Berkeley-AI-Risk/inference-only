; The scratch and FETCH proofs use the same physical and reference execution.
(in-package "SV")

(include-book "native-joint-fetch-slot-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-scratch-from-reset" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local
 (defthmd s14-next-prefix-edge-is-natural
   (implies (natp edge) (natp (1+ edge)))))

(local
 (defthmd s14-natural-edge-unchanged-by-empty-prefix
   (implies (natp edge) (equal (+ 0 edge) edge))))

(local
 (defun s14-observer-and-storage-endpoint-induct
     (bank history prior ghost edge rom phase ref marks defined fetch)
   (if (endp history)
       (list prior ghost phase ref marks defined fetch)
     (b* ((pins (car history))
          (rst (car pins)) (rx (cadr pins))
          ((mv next pre post) (s14-native-observed-rise prior pins))
          ((mv & next-ghost) (s14-physical-record pre post edge ghost)))
       (s14-observer-and-storage-endpoint-induct bank (cdr history)
         next next-ghost (1+ edge) rom (s14-routed-uart-phase-next prior phase rst rx)
         (acl2::m5ds-next pins edge rom ref)
         (s14-original-service-cold-marks-next pins rom ref marks)
         (s14-scratch-service-defined-next bank pins rom ref defined)
         (s14-actual-two-fetch-path-next pins prior ghost edge ref fetch))))))

(defthmd s14-observer-and-scratch-prefixes-use-the-same-physical-and-reference-endpoints
  (b* (((list obs & & obs-ref &) (s14-track-two-fetch-endpoints history prior ghost edge rom ref fetch))
       ((list scratch & scratch-ref & &)
         (s14-joint-defined-scratch-prefix bank history edge rom prior phase ref marks defined)))
    (and (equal obs scratch) (equal obs-ref scratch-ref)))
  :hints (("Goal"
    :induct (s14-observer-and-storage-endpoint-induct
              bank history prior ghost edge rom phase ref marks defined fetch)
    :in-theory (union-theories '(s14-observer-and-storage-endpoint-induct
          (:induction s14-observer-and-storage-endpoint-induct)
          s14-track-two-fetch-endpoints s14-joint-defined-scratch-prefix
          endp (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory)))
   ("Subgoal *1/2"
    :use ((:instance s14-sampled-uart-registers-and-post-snapshot-are-physical (sample (car history))))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-scratch-prefix-fold-appends-an-exact-pin-suffix
  (b* (((list next next-phase next-ref next-marks next-defined)
         (s14-joint-defined-scratch-prefix bank history edge rom prior phase ref marks defined)))
    (implies (natp edge)
      (equal (s14-joint-defined-scratch-prefix bank (append history suffix)
               edge rom prior phase ref marks defined)
             (s14-joint-defined-scratch-prefix bank suffix (+ (len history) edge)
               rom next next-phase next-ref next-marks next-defined))))
  :hints (("Goal"
    :induct (s14-joint-defined-scratch-prefix bank history edge rom prior phase ref marks defined)
    :in-theory (union-theories '(s14-joint-defined-scratch-prefix binary-append len endp
          acl2::associativity-of-+ acl2::commutativity-of-+ acl2::commutativity-2-of-+
          s14-next-prefix-edge-is-natural s14-natural-edge-unchanged-by-empty-prefix
          (:type-prescription len) (:e natp) (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory)))))

(defthmd s14-scratch-clock-inputs-append-at-the-actual-storage-endpoint
  (b* (((list next & next-ref & &)
         (s14-joint-defined-scratch-prefix bank history edge rom prior phase ref marks defined)))
    (implies (natp edge)
      (equal (s14-scratch-service-history-inputs (append history suffix) edge rom prior ref)
             (and (s14-scratch-service-history-inputs history edge rom prior ref)
                  (s14-scratch-service-history-inputs suffix (+ (len history) edge) rom next next-ref)))))
  :hints (("Goal"
    :induct (s14-joint-defined-scratch-prefix bank history edge rom prior phase ref marks defined)
    :in-theory (union-theories '(s14-joint-defined-scratch-prefix s14-scratch-service-history-inputs
          binary-append len endp acl2::associativity-of-+ acl2::commutativity-of-+
          acl2::commutativity-2-of-+ s14-next-prefix-edge-is-natural s14-natural-edge-unchanged-by-empty-prefix
          (:type-prescription len)
          (:e natp) (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory)))))
