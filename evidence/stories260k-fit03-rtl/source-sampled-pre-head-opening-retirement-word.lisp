(in-package "SV")
(include-book "source-embedding-slot-result"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-opening-issue-word"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-observed-operand-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-cropped-embedding-coefficient-is-the-observed-weight-contact
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed &) (s03-core-effect-probe-pair env pre post)))
    (equal (s260-core-pin "weight_q" observed) (s03-head-contact "weight_q" pre)))
  :hints (("Goal"
           :use (s03-the-combined-core-observer-uses-the-exact-source-operand-and-indexed-result-ports)
           :in-theory (union-theories '(s260-port-values s03-measured-paths s260-core-pin s260-pin s03-head-contact
                                        (:e svar) (:e endp) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-defined-embedding-weight-decodes-to-its-signed-ten-bit-value
  (implies (unsigned-byte-p 10 weight)
    (equal (s260-pin-word weight 10 t) (logext 10 weight)))
  :hints (("Goal"
           :in-theory (enable s260-pin-word 4vec-part-select 4vec-zero-ext 4vec-concat
                              4vec-rsh 4vec-shift-core 4vec 4vec->upper 4vec->lower 2vec-p 2vec->val
                              acl2::loghead-identity)
           :do-not-induct t))))

(local (defthmd s03-the-opening-issue-latches-the-encoded-value-of-the-physical-observed-operand
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pin common))
       ((mv next pre post) (s03-work-edge env))
       ((mv observed &) (s03-core-effect-probe-pair env pre post))
       (entry (list 1 0 pc 2 lane 0 0 0 pos limit))
       (word (if (equal pc 0)
                 (s260-pin-word (car (s260-port-values (s260-operand-outputs) observed)) 64 t)
               (s260-pin-word (s260-core-pin "weight_q" observed) 10 t))))
    (implies (and (unsigned-byte-p 1 pc) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (implies (equal pc 0) (equal lane 0))
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (if (equal pc 0)
                      (unsigned-byte-p 9 (s03-saved-tape-fetch prior))
                    (unsigned-byte-p 10 (s03-head-contact "weight_q" pre))))
      (equal (s03-saved-simple-alu-word next) (loghead 64 word))))
  :hints (("Goal"
           :cases ((equal pc 0) (equal pc 1))
           :use ((:instance s03-the-opening-source-clock-releases-its-actual-issue-retirement-and-fetch-ports
                            (age 2) (pins pin) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (age 2) (i lane) (j 0) (k 0) (ell 0) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-a-physical-copy-issue-captures-the-saved-tape-token-in-the-simple-alu
                            (pins pin) (common (s260-source-configuration)))
                 (:instance s03-the-actual-opening-issue-observer-reads-the-full-saved-tape-token)
                 (:instance stories260k-fit03-a-physical-embedding-issue-saves-the-sign-extended-trained-weight-in-the-simple-alu
                            (pins pin) (common (s260-source-configuration)))
                 (:instance s03-the-cropped-embedding-coefficient-is-the-observed-weight-contact
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance s03-a-defined-embedding-weight-decodes-to-its-signed-ten-bit-value
                            (weight (s03-head-contact "weight_q" (mv-nth 1 (s03-work-edge
                                     (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                 (:instance bitops::unsigned-byte-p-incr
                            (bitops::a 9) (bitops::b 64) (bitops::x (s03-saved-tape-fetch prior))))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p acl2::loghead-identity
                                        s03-embedding-cursor-successor (:e natp) (:e <) (:e equal) (:e member-equal)
                                        (:e expt) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (pin '(car work))
       (env `(s03-source-edge-environment prior ,pin ,common))
       (next `(mv-nth 0 (s03-work-edge ,env)))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (post `(mv-nth 2 (s03-work-edge ,env)))
       (observed `(mv-nth 0 (s03-core-effect-probe-pair ,env ,pre ,post)))
       (held `(s03-service-state-after-pins work prior ,common))
       (retire `(mv-nth 1 (s03-work-edge (s03-source-edge-environment ,held retire-pin ,common))))
       (entry '(list 1 0 pc 2 lane 0 0 0 pos limit))
       (word `(if (equal pc 0)
                  (s260-pin-word (car (s260-port-values (s260-operand-outputs) ,observed)) 64 t)
                (s260-pin-word (s260-core-pin "weight_q" ,observed) 10 t))))
    `(defthmd stories260k-fit03-a-released-opening-slot-retires-the-value-measured-at-its-issue
       (implies (and (unsigned-byte-p 1 pc) (s14-progress-domain ,entry)
                     (equal (s03-pre-head-saved-cursor prior) ,entry)
                     (implies (equal pc 0) (equal lane 0))
                     (consp work) (equal (len work) 5)
                     (s03-released-uncancelled-core-pin-prefix-p work prior ,common)
                     (if (equal pc 0)
                         (unsigned-byte-p 9 (s03-saved-tape-fetch prior))
                       (unsigned-byte-p 10 (s03-head-contact "weight_q" ,pre)))
                     (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" ,retire) 0))
         (and (equal (s03-saved-simple-alu-word ,next) (loghead 64 ,word))
              (equal (s03-head-contact "store" ,retire) 1)
              (equal (s03-head-contact "result" ,retire) (loghead 64 ,word))))
       :hints (("Goal"
                :use ((:instance s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                                 (pins work) (common ,common))
                      (:instance s03-the-opening-issue-latches-the-encoded-value-of-the-physical-observed-operand (pin ,pin))
                      (:instance bitops::unsigned-byte-p-of-loghead
                                 (bitops::size 64) (bitops::size1 64) (bitops::i ,word))
                      (:instance s03-five-released-opening-work-clocks-deliver-the-issued-word-to-the-measured-retirement
                                 (common ,common) (word (loghead 64 ,word))))
                :in-theory (union-theories '((:e integerp) (:e nfix) (:e <) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
