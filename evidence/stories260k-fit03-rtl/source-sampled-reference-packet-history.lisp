(in-package "SV")
(include-book "reference-sampled-packet-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-parsed-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-receiver-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-transmitting-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-history-state-projections"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd s03-a-decoded-defined-uart-receiver-exposes-either-no-byte-or-one-eight-bit-byte
  (b* ((byte (nth 6 (s14-rx-decode receiver))))
    (implies (s14-rxp receiver)
      (or (null byte) (unsigned-byte-p 8 byte))))
  :hints (("Goal"
           :in-theory (enable s14-rxp s14-rx-widths s14-rx-decode nth)
           :do-not-induct t)))

(local (defthmd s03-an-asserted-reset-clears-the-reference-partial-packet-and-resets-the-receiver
  (b* (((mv after & &) (acl2::ts-cycle pin edge rom sampled)))
    (implies (equal (car pin) 0)
      (and (equal (acl2::tp-get :partial after) nil)
           (equal (acl2::tp-get :rx after) (acl2::tp-rx-reset)))))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::ts-cycle car-cons cdr-cons (:e acl2::ts-reset)
                                        (:e acl2::tp-get) (:e acl2::tp-rx-reset) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-every-binary-reference-clock-keeps-an-aligned-receiver-and-a-typed-packet-prefix
  (b* (((mv after & &) (acl2::ts-cycle pin edge rom sampled))
       (next-rx (s14-rx-next receiver (cadr pin) (car pin)))
       (partial (acl2::tp-get :partial sampled))
       (next-partial (acl2::tp-get :partial after)))
    (implies (and (bitp (car pin)) (bitp (cadr pin))
                  (s14-rxp receiver) (equal (s14-rx-decode receiver) (acl2::tp-get :rx sampled))
                  (s03-parser-prefix-p partial) (s03-settings-byte-list-p partial))
      (and (s14-rxp next-rx)
           (equal (s14-rx-decode next-rx) (acl2::tp-get :rx after))
           (s03-parser-prefix-p next-partial) (s03-settings-byte-list-p next-partial))))
  :hints (("Goal"
           :use ((:instance s14-rx-step-correspondence (s receiver) (pin (cadr pin)) (reset (car pin)))
                 s03-an-asserted-reset-clears-the-reference-partial-packet-and-resets-the-receiver
                 s03-a-decoded-defined-uart-receiver-exposes-either-no-byte-or-one-eight-bit-byte
                 (:instance acl2::s03-every-released-reference-cycle-advances-the-receiver-from-the-binary-input-clock
                            (acl2::pins pin) (acl2::edge edge) (acl2::rom rom) (acl2::sampled sampled))
                 (:instance s03-the-reference-cycle-saves-the-parser-result-unless-the-sampler-commits (pins pin))
                 (:instance s03-a-transmitting-reference-clock-advances-only-the-uarts-and-emits-no-work
                            (pins pin) (reference sampled) (field :partial))
                 (:instance s03-reference-parsing-preserves-a-defined-bounded-prefix-and-decodes-a-byte-opcode
                            (byte (nth 6 (acl2::tp-get :rx sampled)))
                            (partial (acl2::tp-get :partial sampled)) (wait (acl2::tp-get :wait sampled))))
           :in-theory (union-theories '(bitp (:e member-equal) (:e s03-parser-prefix-p)
                                        (:e s03-settings-byte-list-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defun s03-reference-receiver-and-packet-history (pins edge rom sampled receiver)
  (if (endp pins) (list sampled receiver)
    (b* (((mv next & &) (acl2::ts-cycle (car pins) edge rom sampled)))
      (s03-reference-receiver-and-packet-history (cdr pins) (1+ edge) rom next
        (s14-rx-next receiver (cadar pins) (caar pins)))))))

(local (defthmd s03-the-binary-reference-history-preserves-the-packet-prefix-and-receiver
  (let ((partial (acl2::tp-get :partial
                    (acl2::s03-sampled-reference-after-pins pins edge rom sampled))))
    (implies (and (natp edge) (acl2::tp-pins-p pins)
                  (s14-rxp receiver) (equal (s14-rx-decode receiver) (acl2::tp-get :rx sampled))
                  (s03-parser-prefix-p (acl2::tp-get :partial sampled))
                  (s03-settings-byte-list-p (acl2::tp-get :partial sampled)))
      (and (s03-parser-prefix-p partial) (s03-settings-byte-list-p partial))))
  :hints (("Goal"
           :induct (s03-reference-receiver-and-packet-history pins edge rom sampled receiver)
           :in-theory (union-theories '(s03-reference-receiver-and-packet-history
                                        (:induction s03-reference-receiver-and-packet-history)
                                        acl2::s03-sampled-reference-after-pins acl2::tp-pins-p
                                        natp nfix endp car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance s03-every-binary-reference-clock-keeps-an-aligned-receiver-and-a-typed-packet-prefix
                            (pin (car pins))))
           :do-not-induct t))))

(defthmd stories260k-fit03-every-binary-reference-history-from-reset-has-a-typed-parser-prefix
  (implies (and (natp edge) (acl2::tp-pins-p pins))
    (let ((partial (acl2::tp-get :partial (acl2::s03-sampled-reference-after-pins pins edge rom (acl2::ts-reset)))))
      (and (s03-parser-prefix-p partial) (s03-settings-byte-list-p partial))))
  :hints (("Goal"
           :use ((:instance s03-the-binary-reference-history-preserves-the-packet-prefix-and-receiver
                            (sampled (acl2::ts-reset)) (receiver '(0 0 0 0 1 1 0 0))))
           :in-theory (union-theories '((:e acl2::ts-reset) (:e acl2::tp-get) (:e s14-rxp)
                                        (:e s14-rx-decode) (:e s03-parser-prefix-p)
                                        (:e s03-settings-byte-list-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
