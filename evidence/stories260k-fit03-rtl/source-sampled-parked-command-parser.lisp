(in-package "SV")
(include-book "source-sampled-parked-idle-header"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-packet-deadline"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-parked-command-tape-through-length-129-is-an-eight-bit-word
  (implies (<= (len tape) 129) (unsigned-byte-p 8 (len tape)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(local (defthmd s03-the-idle-header-wait-and-receiver-contacts-project-the-parser-values
  (and (equal (nth 9 (s03-measured-paths *s03-packet-inputs* pre)) (s260-pin "wait_clocks" pre))
       (equal (s03-measured-paths '("rx_valid" "rx_byte") pre)
              (list (s260-pin "rx_valid" pre) (s260-pin "rx_byte" pre)))
       (implies (s03-physical-packet-header-state-p pre partial wait length 0 0 0 0)
         (and (equal (s260-pin "wait_clocks" pre) wait) (equal (s260-pin "core_busy" pre) 0)
              (equal (s260-pin "sample_busy" pre) 0) (equal (s260-pin "done" pre) 0))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-physical-packet-header-state-p s03-measured-paths s260-pin
                                        nth car-cons cdr-cons (:e zp) (:e binary-+) (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-defined-parked-parser-input-layout-covers-the-physical-transition
  (implies (and (s03-parser-inputs-defined-at-clock-p pre)
                (s03-physical-packet-header-state-p pre partial (s260-pin "wait_clocks" pre) length 0 0 0 0))
    (s03-measured-parser-reference-clock-p pre partial (s260-pin "rx_valid" pre) (s260-pin "rx_byte" pre)
                                          (s260-pin "wait_clocks" pre) length 0 0))
  :hints (("Goal"
           :in-theory (union-theories '(s03-parser-inputs-defined-at-clock-p s03-physical-packet-header-state-p
                                        s03-measured-parser-reference-clock-p s03-measured-paths s260-pin
                                        car-cons cdr-cons cons-equal (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (clock `(s03-configured-source-edge prior pin ,common))
       (pre `(mv-nth 1 ,clock)) (after `(mv-nth 0 ,clock))
       (tape '(acl2::tp-get :tape reference))
       (length `(len ,tape))
       (partial '(acl2::tp-get :partial reference))
       (wait `(s260-pin "wait_clocks" ,pre))
       (ref-wait '(acl2::tp-get :wait reference))
       (parsed `(acl2::ts-parse (nth 6 (acl2::tp-get :rx reference)) ,partial ,ref-wait))
       (base `((s03-sampled-parked-command-state-p prior ghost reference cursor)
               (equal (car pin) 1) (bitp (cadr pin)) (not (acl2::tp-get :tx reference))
               (acl2::s03-reference-settings-deadline-p reference)
               (<= ,length 129) (unsigned-byte-p 8 (nfix (acl2::tp-get :cached reference)))))
       (header `(s03-physical-packet-header-state-p ,pre ,partial ,wait ,length 0 0 0 0)))
    `(progn
       (local (defthmd s03-the-related-parked-command-has-the-measured-parser-transition-layout
         (implies (and ,@base)
           (and ,header
                (s03-parser-inputs-defined-at-clock-p ,pre)
                (s03-measured-parser-reference-clock-p ,pre ,partial (s260-pin "rx_valid" ,pre)
                                                      (s260-pin "rx_byte" ,pre) ,wait ,length 0 0)
                (implies (equal (cadr ,partial) 3) (equal ,wait ,ref-wait))))
         :hints (("Goal"
                  :use (stories260k-fit03-a-released-parked-command-clock-derives-the-actual-idle-parser-header
                        (:instance s03-a-parked-command-tape-through-length-129-is-an-eight-bit-word (tape ,tape))
                        (:instance s03-the-idle-header-wait-and-receiver-contacts-project-the-parser-values
                                   (pre ,pre) (partial ,partial) (wait (nth 5 (s03-saved-parser-and-counters prior))) (length ,length))
                        (:instance s03-the-defined-parked-parser-input-layout-covers-the-physical-transition
                                   (pre ,pre) (partial ,partial) (length ,length))
                        (:instance s03-a-released-parser-clock-has-defined-inputs-from-related-saved-packet-and-serializer-state
                                   (pins pin) (common ,common) (tx nil)))
                  :in-theory (union-theories '(s03-sampled-parked-command-state-p s03-service-command-state-matches-reference-p
                                               (:e bitp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-released-parked-command-clock-matches-the-parsed-byte-and-keeps-the-saved-parser-defined
         (implies (and ,@base)
           (and (s03-saved-parser-matches-reference-p ,after (mv-nth 1 ,parsed) (mv-nth 2 ,parsed))
                (s03-saved-parser-fields-defined-p ,after)))
         :hints (("Goal"
                  :use (s03-the-related-parked-command-has-the-measured-parser-transition-layout
                        (:instance s03-the-idle-header-wait-and-receiver-contacts-project-the-parser-values
                                   (pre ,pre) (partial ,partial) (wait ,wait) (length ,length))
                        (:instance stories260k-fit03-a-released-nonterminal-physical-edge-carries-the-reference-parser-state-to-the-next-saved-clock
                                   (pins pin) (common ,common) (partial ,partial) (wait ,wait)
                                   (length ,length) (core-busy 0) (sampler-busy 0))
                        (:instance s03-the-reference-parser-only-reads-the-wait-counter-for-a-partial-settings-packet
                                   (byte (nth 6 (acl2::tp-get :rx reference))) (partial ,partial)
                                   (physical-wait ,wait) (reference-wait ,ref-wait))
                        (:instance s03-the-clocked-source-parser-keeps-defined-saved-fields-and-clears-the-index-during-replies
                                   (pins pin) (common ,common)))
                  :in-theory (union-theories '(s03-configured-source-edge s03-sampled-parked-command-state-p
                                               s03-service-command-state-matches-reference-p car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
