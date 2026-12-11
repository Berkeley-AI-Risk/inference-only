(in-package "SV")
(include-book "source-sampled-step-parser-and-receiver"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-step-counter-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-step-tape-and-generator"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-derived-hold-headers"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-an-accepted-step-has-a-positive-length-and-defined-cached-word
  (implies (and (consp (acl2::tp-get :tape reference))
                (<= (len (acl2::tp-get :tape reference)) 128)
                (acl2::s03-sampled-tape-has-an-uncached-suffix-p reference))
    (and (< 0 (len (acl2::tp-get :tape reference)))
         (unsigned-byte-p 8 (nfix (acl2::tp-get :cached reference)))))
  :hints (("Goal"
           :in-theory (enable len unsigned-byte-p integer-range-p acl2::s03-sampled-tape-has-an-uncached-suffix-p)))))

(local (defthmd s03-the-next-numbered-step-clock-is-natural
  (implies (natp edge) (natp (1+ edge)))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pin ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (raw `(mv-nth 0 (s03-work-edge ,env)))
       (obs '(s03-observe-sampled-source-edge prior pin edge ghost))
       (next `(mv-nth 0 ,obs)) (after-ghost `(mv-nth 2 ,obs))
       (ref `(mv-nth 0 (acl2::ts-cycle pin edge ,rom reference)))
       (tape '(acl2::tp-get :tape reference))
       (base `((s03-related-step-launch-entry-p prior ghost reference cursor ,rom)
               (equal (car pin) 1) (bitp (cadr pin))
               (acl2::s03-sampled-reference-receives-step-p reference))))
    `(progn
       (defthmd s03-the-related-accepted-step-derives-the-actual-physical-launch-pins
         (implies (and ,@base)
           (and (s03-idle-core-accepts-the-measured-launch-p ,pre)
                (equal (s260-pin "start" ,pre) 1)))
         :hints (("Goal"
                  :use (s03-an-accepted-step-has-a-positive-length-and-defined-cached-word
                        stories260k-fit03-a-released-parked-command-clock-derives-the-actual-idle-parser-header
                        (:instance s03-the-released-source-step-request-launches-the-idle-core-without-a-reply
                                   (pins pin) (common ,common) (sampled reference)
                                   (physical-wait (nth 5 (s03-saved-parser-and-counters prior)))
                                   (length (len ,tape)) (winner 0))
                        (:instance s03-an-accepted-core-launch-has-the-service-start-pin-high (env ,env)))
                  :in-theory (union-theories '(s03-related-step-launch-entry-p s03-sampled-parked-command-state-p
                                               s03-service-command-state-matches-reference-p (:e equal) (:e <))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t)))
       (local (defthmd s03-one-accepted-step-has-the-same-successor-in-the-work-and-configured-observers
         (and (equal ,next ,raw)
              (equal ,next (mv-nth 0 (s03-configured-source-edge prior pin ,common))))
         :hints (("Goal"
                  :use ((:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx (pins pin))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                                   (pins pin) (common ,common)))
                  :in-theory (union-theories '(s03-trained-work-edge) (theory 'minimal-theory))
                  :do-not-induct t))))
       (defthmd stories260k-fit03-an-accepted-step-establishes-the-complete-saved-working-command-relation
         (implies (and ,@base (natp edge))
           (and (s03-working-hold-command-frame-p (list ,next (1+ edge) ,after-ghost ,ref))
                (s03-typed-sampler-registers-p (s03-service-sampler-state ,next))
                (equal (car (s03-service-sampler-state ,next)) 0)
                (consp (acl2::tp-get :plan ,ref))
                (equal (car ,after-ghost) (acl2::tp-get :owner ,ref))
                (not (acl2::tp-get :tx ,ref))))
         :hints (("Goal"
                  :use (s03-the-related-accepted-step-derives-the-actual-physical-launch-pins
                        s03-an-accepted-step-has-a-positive-length-and-defined-cached-word
                        s03-the-next-numbered-step-clock-is-natural
                        s03-one-accepted-step-has-the-same-successor-in-the-work-and-configured-observers
                        stories260k-fit03-an-accepted-step-leaves-related-saved-parser-and-receiver-state
                        stories260k-fit03-a-measured-accepted-step-launch-keeps-the-physical-tape-and-all-sampler-words
                        (:instance stories260k-fit03-an-accepted-step-preserves-the-two-saved-service-counters
                                   (pins pin) (common ,common))
                        (:instance acl2::s03-an-accepted-reference-step-sets-the-working-owner-and-opens-the-first-instruction
                                   (acl2::s reference) (acl2::pin pin) (acl2::edge edge) (acl2::rom ,rom))
                        stories260k-fit03-a-related-accepted-step-matches-the-launch-clock-and-starts-at-the-first-scheduled-instruction)
                  :in-theory (union-theories '(s03-working-hold-command-frame-p s03-related-step-launch-entry-p
                                               s03-sampled-parked-command-state-p s03-service-command-state-matches-reference-p
                                               car-cons cdr-cons (:e equal) (:e <))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
