(in-package "SV")
(include-book "source-sampled-parser-input-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-packet-deadline"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-preterminal-command-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-settings-deadline"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-physical-parser-clock-layout-is-covered-by-the-matched-active-sampler-header
  (b* ((length (len (acl2::tp-get :tape sampled)))
       (partial (acl2::tp-get :partial sampled))
       (valid (s260-pin "rx_valid" pre))
       (byte (s260-pin "rx_byte" pre))
       (wait (s260-pin "wait_clocks" pre)))
    (implies (and (s03-parser-inputs-defined-at-clock-p pre)
                  (s03-physical-packet-header-state-p pre partial wait length 0 1 0 0))
      (s03-measured-parser-reference-clock-p pre partial valid byte wait length 0 1)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-parser-inputs-defined-at-clock-p s03-physical-packet-header-state-p
                                        s03-measured-parser-reference-clock-p s03-measured-paths s260-pin
                                        car-cons cdr-cons cons-equal (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-parser-byte-contacts-are-the-measured-pair
  (equal (s03-measured-paths '("rx_valid" "rx_byte") pre)
         (list (s260-pin "rx_valid" pre) (s260-pin "rx_byte" pre)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin car-cons cdr-cons (:e endp) (:e svar))
                                      (theory 'minimal-theory))))))

(local (defthm s03-a-natural-reference-settings-wait-is-already-normalized
  (implies (natp wait) (equal (nfix wait) wait))))

(make-event
  (b* ((common '(s260-source-configuration))
       (configured `(s03-configured-source-edge prior pin ,common))
       (pre `(mv-nth 1 ,configured))
       (next `(mv-nth 0 ,configured))
       (rom 'rom)
       (reference `(mv-nth 0 (acl2::ts-cycle pin edge ,rom sampled)))
       (lens '(len (acl2::tp-get :tape sampled)))
       (rx '(acl2::tp-get :rx sampled))
       (partial '(acl2::tp-get :partial sampled))
       (wait '(acl2::tp-get :wait sampled))
       (physical-wait `(s260-pin "wait_clocks" ,pre))
       (parsed `(acl2::ts-parse (nth 6 ,rx) ,partial ,physical-wait))
       (boundary
        `((equal (car pin) 1) (bitp (cadr pin))
          (s14-rxp (s03-receiver-state prior))
          (equal (s14-rx-decode (s03-receiver-state prior)) ,rx)
          (s03-parser-inputs-defined-at-clock-p ,pre)
          (s03-physical-packet-header-state-p ,pre ,partial ,physical-wait ,lens 0 1 0 0)
          (implies (equal (cadr ,partial) 3) (equal ,physical-wait ,wait))
          (not (acl2::tp-get :plan sampled)) (not (acl2::tp-get :tx sampled))
          (acl2::tp-get :phase sampled)
          (implies (equal (acl2::tp-get :phase sampled) :cross)
            (< (nfix (acl2::tp-get :row sampled)) 511))
          (not (acl2::s03-sampled-reference-receives-clear-p sampled))
          (acl2::s03-reference-settings-deadline-p sampled))))
    `(progn
       (local (defthmd s03-the-released-active-sampler-clock-copies-the-actual-parser-byte-result-into-saved-state
         (implies (and ,@boundary)
           (s03-saved-parser-matches-reference-p ,next (mv-nth 1 ,parsed) (mv-nth 2 ,parsed)))
         :hints (("Goal"
                  :use ((:instance s03-the-physical-parser-clock-layout-is-covered-by-the-matched-active-sampler-header (pre ,pre))
                        (:instance s03-the-parser-byte-contacts-are-the-measured-pair (pre ,pre))
                        (:instance stories260k-fit03-a-released-nonterminal-physical-edge-carries-the-reference-parser-state-to-the-next-saved-clock
                                   (common ,common) (pins pin) (partial ,partial) (wait ,physical-wait)
                                   (length ,lens) (core-busy 0) (sampler-busy 1)))
                  :in-theory (union-theories '(s03-configured-source-edge car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-released-preterminal-sampler-clock-maintains-the-related-defined-parser-and-settings-deadline
         (implies (and ,@boundary)
           (and (s03-saved-parser-matches-reference-p ,next (acl2::tp-get :partial ,reference)
                                                     (nfix (acl2::tp-get :wait ,reference)))
                (s03-saved-parser-fields-defined-p ,next)
                (acl2::s03-reference-settings-deadline-p ,reference)))
         :hints (("Goal"
                  :use (s03-the-released-active-sampler-clock-copies-the-actual-parser-byte-result-into-saved-state
                        (:instance s03-the-reference-parser-only-reads-the-wait-counter-for-a-partial-settings-packet
                                   (byte (nth 6 ,rx)) (partial ,partial) (physical-wait ,physical-wait) (reference-wait ,wait))
                        (:instance acl2::s03-the-released-preterminal-reference-sampler-preserves-the-command-fields-and-parser-result
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::s sampled) (acl2::field :cached))
                        (:instance acl2::s03-every-sampled-reference-clock-keeps-the-settings-deadline-in-range
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::s sampled))
                        (:instance s03-the-clocked-source-parser-keeps-defined-saved-fields-and-clears-the-index-during-replies
                                   (pins pin) (common ,common)))
                  :in-theory (union-theories '(s03-saved-parser-matches-reference-p
                                               acl2::s03-reference-settings-deadline-p s03-a-natural-reference-settings-wait-is-already-normalized
                                               (:e member-equal) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
