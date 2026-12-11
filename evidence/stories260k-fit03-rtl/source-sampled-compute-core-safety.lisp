(in-package "SV")
(include-book "source-sampled-head-exponential-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-to-related-sampler"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-active-sampler-core-safety"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-cache-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-terminal-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (head '(append clear macs))
       (next `(s03-service-state-after-pins ,head prior ,common)))
    `(defthmd stories260k-fit03-the-released-related-head-enters-sampling-with-the-actual-parked-core-safe
       (implies (and (s03-related-sampled-head-entry-p prior edge ghost sampled cursor pos ram)
                     (s03-saved-exponential-response-is-safe-p prior) (acl2::tp-pins-p ,head)
                     (equal (len clear) 4096) (equal (len macs) 262144)
                     (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,head edge ,rom sampled))
         (and (s03-physical-core-engines-are-parked-p ,next) (s03-sampled-parked-core-safety-p ,next)))
       :hints (("Goal"
                :use (stories260k-fit03-a-complete-related-binary-head-releases-every-real-clock-and-preserves-the-command-relation
                      stories260k-fit03-the-complete-related-head-parks-the-three-physical-engine-busy-registers
                      (:instance stories260k-fit03-every-released-binary-head-prefix-preserves-the-saved-exponential-response
                                 (pins ,head)))
                :in-theory (union-theories '(s03-related-sampled-head-entry-p s03-sampled-parked-core-safety-p
                                             acl2::len-of-append (:e s03-head-live-cursor-p) (:e s03-head-clocks-left)
                                             (:e binary-+) (:e <) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))

(make-event
  (b* ((rom 'acl2::*s14-trained-rom*)
       (common '(s260-source-configuration))
       (seen `(s03-source-and-reference-state-after-clocks pins prior edge ghost ,rom sampled))
       (next `(car ,seen))
       (budget '(s03-saved-local-sampler-clock-budget (s03-service-sampler-state prior))))
    `(progn
       (defthmd stories260k-fit03-the-related-released-preterminal-sampler-keeps-the-actual-parked-core-safe
         (implies (and (s03-related-active-sampler-state-p prior edge ghost sampled cursor)
                       (acl2::tp-pins-p pins) (< (len pins) ,budget)
                       (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p pins edge ,rom sampled)
                       (s03-sampled-parked-core-safety-p prior))
           (s03-sampled-parked-core-safety-p ,next))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-every-related-preterminal-sampler-prefix-derives-the-measured-release-and-preserves-the-command-relation
                                   (rom ,rom))
                        (:instance stories260k-fit03-every-binary-released-sampling-prefix-through-the-last-clock-keeps-the-core-safe-and-parked)
                        (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                   (rom ,rom) (reference sampled)))
                  :in-theory (union-theories '(s03-related-active-sampler-state-p s03-active-sampler-command-history-state-p)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t)))
       (defthmd stories260k-fit03-the-related-last-sampling-clock-keeps-the-actual-parked-core-safe
         (implies (and (equal (car pins) 1) (bitp (cadr pins))
                       (s03-related-active-sampler-state-p prior edge ghost sampled cursor)
                       (equal ,budget 1) (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                       (s03-sampled-parked-core-safety-p prior))
           (s03-sampled-parked-core-safety-p (mv-nth 0 (s03-observe-sampled-source-edge prior pins edge ghost))))
         :hints (("Goal"
                  :use (stories260k-fit03-the-related-last-sampling-pin-establishes-the-physical-terminal-controls
                        (:instance s03-a-released-uncancelled-active-sampler-clock-keeps-the-actual-core-safe-and-parked
                                   (pin pins))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (common ,common))
                        s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx)
                  :in-theory (union-theories '(s03-related-active-sampler-state-p s03-active-sampler-command-history-state-p
                                               s03-trained-work-edge)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
