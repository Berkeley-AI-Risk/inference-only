(in-package "SV")
(include-book "source-sampled-step-related-launch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parked-command-parser"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-receiver-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-started-command"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-parsed-reference-step-clears-the-partial-packet-and-wait
  (let ((parsed (acl2::ts-parse (nth 6 (acl2::tp-get :rx reference))
                               (acl2::tp-get :partial reference)
                               (acl2::tp-get :wait reference))))
    (implies (acl2::s03-sampled-reference-receives-step-p reference)
      (and (not (mv-nth 1 parsed)) (equal (mv-nth 2 parsed) 0))))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::s03-sampled-reference-receives-step-p acl2::ts-parse
                                        mv-nth car-cons cdr-cons (:e consp) (:e equal) (:e eq) (:e eql) (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-nonempty-uncached-suffix-within-context-has-a-defined-cache-counter
  (implies (and (acl2::s03-sampled-tape-has-an-uncached-suffix-p reference)
                (consp (acl2::tp-get :tape reference))
                (<= (len (acl2::tp-get :tape reference)) 128))
    (unsigned-byte-p 8 (nfix (acl2::tp-get :cached reference))))
  :hints (("Goal"
           :in-theory (enable acl2::s03-sampled-tape-has-an-uncached-suffix-p unsigned-byte-p integer-range-p)))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (obs '(s03-observe-sampled-source-edge prior pin edge ghost))
       (next `(mv-nth 0 ,obs))
       (raw `(mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pin ,common))))
       (receiver `(s03-receiver-state ,next))
       (ref `(mv-nth 0 (acl2::ts-cycle pin edge ,rom reference)))
       (base `((s03-related-step-launch-entry-p prior ghost reference cursor ,rom)
               (equal (car pin) 1) (bitp (cadr pin))
               (acl2::s03-sampled-reference-receives-step-p reference))))
    `(progn
       (local (defthmd s03-the-step-observer-and-configured-clock-use-the-same-saved-successor
         (and (equal ,next ,raw)
              (equal ,next (mv-nth 0 (s03-configured-source-edge prior pin ,common))))
         :hints (("Goal"
                  :use ((:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx (pins pin))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                                   (pins pin) (common ,common)))
                  :in-theory (union-theories '(s03-trained-work-edge) (theory 'minimal-theory))
                  :do-not-induct t))))
       (defthmd stories260k-fit03-an-accepted-step-leaves-related-saved-parser-and-receiver-state
         (implies (and ,@base)
           (and (s03-saved-parser-matches-reference-p ,next (acl2::tp-get :partial ,ref) (nfix (acl2::tp-get :wait ,ref)))
                (s03-saved-parser-fields-defined-p ,next)
                (s14-rxp ,receiver) (equal (s14-rx-decode ,receiver) (acl2::tp-get :rx ,ref))
                (acl2::s03-reference-settings-deadline-p ,ref)))
         :hints (("Goal"
                  :use (s03-the-parsed-reference-step-clears-the-partial-packet-and-wait
                        s03-a-nonempty-uncached-suffix-within-context-has-a-defined-cache-counter
                        s03-the-step-observer-and-configured-clock-use-the-same-saved-successor
                        stories260k-fit03-a-released-parked-command-clock-matches-the-parsed-byte-and-keeps-the-saved-parser-defined
                        (:instance acl2::s03-an-accepted-reference-step-sets-the-working-owner-and-opens-the-first-instruction
                                   (acl2::rom ,rom) (acl2::pin pin) (acl2::edge edge) (acl2::s reference))
                        (:instance acl2::s03-every-sampled-reference-clock-keeps-the-settings-deadline-in-range
                                   (acl2::rom ,rom) (acl2::pins pin) (acl2::edge edge) (acl2::s reference))
                        (:instance s03-a-released-pin-preserves-source-and-reference-receiver-alignment-during-every-command
                                   (pins pin) (sampled reference) (rom ,rom) (common ,common)))
                  :in-theory (union-theories '(s03-related-step-launch-entry-p s03-sampled-parked-command-state-p
                                               s03-service-command-state-matches-reference-p (:e nfix) (:e equal) (:e <))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
