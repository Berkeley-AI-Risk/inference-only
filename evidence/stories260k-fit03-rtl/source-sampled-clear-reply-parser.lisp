(in-package "SV")
(include-book "source-sampled-clear-related-header"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parser-input-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parser-saved-bounds"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-clear-header-gives-defined-core-sampler-and-done-pins
  (implies (s03-physical-packet-header-state-p pre partial wait length core sample 0 0)
    (and (bitp (s260-pin "core_busy" pre)) (bitp (s260-pin "sample_busy" pre))
         (bitp (s260-pin "done" pre)) (unsigned-byte-p 8 length)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-physical-packet-header-state-p s03-measured-paths s260-pin
                                        car-cons cdr-cons (:e endp) (:e svar) (:e bitp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (pin-edge `(s03-configured-source-edge prior pin ,common))
       (pre `(mv-nth 1 ,pin-edge))
       (core '(car (s03-pre-head-saved-cursor prior)))
       (phase '(car (s03-service-sampler-state prior)))
       (length '(len (acl2::tp-get :tape reference)))
       (wait '(nth 5 (s03-saved-parser-and-counters prior))))
    `(defthmd stories260k-fit03-a-related-clear-edge-leaves-all-saved-parser-fields-defined-for-the-reply
       (implies (and (equal (car pin) 1) (s03-service-command-state-matches-reference-p prior reference)
                     (s03-saved-parser-fields-defined-p prior) (s03-saved-transmit-state-matches-reference-p prior cursor nil)
                     (acl2::s03-reference-settings-deadline-p reference) (<= ,length 128)
                     (unsigned-byte-p 8 (nfix (acl2::tp-get :cached reference)))
                     (bitp ,core) (unsigned-byte-p 4 ,phase)
                     (acl2::s03-sampled-reference-receives-clear-p reference))
         (s03-saved-parser-fields-defined-p (mv-nth 0 ,pin-edge)))
       :hints (("Goal"
                :use (stories260k-fit03-a-related-clear-clock-derives-the-physical-header-with-completion-suppressed
                      (:instance s03-a-clear-header-gives-defined-core-sampler-and-done-pins
                                 (pre ,pre) (partial (acl2::tp-get :partial reference)) (wait ,wait) (length ,length)
                                 (core ,core) (sample (if (equal ,phase 0) 0 1)))
                      (:instance s03-a-released-parser-clock-has-defined-inputs-from-related-saved-packet-and-serializer-state
                                 (pins pin) (common ,common) (tx nil))
                      (:instance s03-the-clocked-source-parser-keeps-defined-saved-fields-and-clears-the-index-during-replies
                                 (pins pin) (common ,common)))
                :in-theory (union-theories '(s03-service-command-state-matches-reference-p (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
