(in-package "SV")
(include-book "source-sampled-working-parser-header"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-working-parser-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-working-tape-and-generator"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-working-tape-counters"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-receiver-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-matched-working-header-projects-the-wait-and-defined-busy-controls
  (and (equal (nth 9 (s03-measured-paths *s03-packet-inputs* pre))
              (s260-pin "wait_clocks" pre))
       (implies (s03-physical-packet-header-state-p pre partial wait length 1 0 0 0)
         (and (equal (s260-pin "core_busy" pre) 1)
              (equal (s260-pin "sample_busy" pre) 0)
              (equal (s260-pin "done" pre) 0))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-physical-packet-header-state-p s03-measured-paths s260-pin
                                        nth car-cons cdr-cons (:e zp) (:e binary-+) (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-related-cached-and-tape-lengths-provide-defined-physical-counter-words
  (implies (and (s03-service-command-state-matches-reference-p prior sampled)
                (<= (len (acl2::tp-get :tape sampled)) 128)
                (unsigned-byte-p 8 (nfix (acl2::tp-get :cached sampled))))
    (and (unsigned-byte-p 8 (len (acl2::tp-get :tape sampled)))
         (unsigned-byte-p 8 (nth 6 (s03-saved-parser-and-counters prior)))
         (unsigned-byte-p 8 (nth 7 (s03-saved-parser-and-counters prior)))))
  :hints (("Goal"
           :in-theory (enable s03-service-command-state-matches-reference-p unsigned-byte-p integer-range-p)))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (configured `(s03-configured-source-edge prior pin ,common))
       (pre `(mv-nth 1 ,configured))
       (next `(mv-nth 0 ,configured))
       (work-pre `(mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin ,common))))
       (reference `(mv-nth 0 (acl2::ts-cycle pin edge ,rom sampled)))
       (partial '(acl2::tp-get :partial sampled))
       (wait `(s260-pin "wait_clocks" ,pre))
       (old-tape '(acl2::tp-get :tape sampled))
       (old-cache '(nfix (acl2::tp-get :cached sampled)))
       (seed '(s03-saved-seed-and-generator prior))
       (boundary
        `((equal (car pin) 1) (bitp (cadr pin))
          (equal (s03-pre-head-saved-cursor prior) (list 1 0 pc age i j k ell pos limit))
          (natp pc) (< pc 99) (equal (car (s03-service-sampler-state prior)) 0)
          (s03-service-command-state-matches-reference-p prior sampled)
          (s03-saved-parser-fields-defined-p prior)
          (s03-seed-word-tuple-defined-p ,seed)
          (s03-saved-transmit-state-matches-reference-p prior tx-cursor nil)
          (<= (len ,old-tape) 128) (unsigned-byte-p 8 ,old-cache)
          (acl2::s03-reference-settings-deadline-p sampled)
          (consp (acl2::tp-get :plan sampled)) (not (acl2::tp-get :tx sampled))
          (not (acl2::s03-sampled-reference-receives-clear-p sampled))))
       (header
        `((s03-parser-inputs-defined-at-clock-p ,pre)
          (s03-physical-packet-header-state-p ,pre ,partial ,wait (len ,old-tape) 1 0 0 0)
          (implies (equal (cadr ,partial) 3) (equal ,wait (acl2::tp-get :wait sampled)))
          (equal (s03-head-contact "cancel" ,work-pre) 0))))
    `(progn
       (local (defthmd s03-related-working-command-state-supplies-the-actual-physical-parser-premises
         (implies (and ,@boundary) (and ,@header))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-the-released-working-clock-derives-its-parser-header-from-related-saved-state)
                        (:instance s03-a-matched-working-header-projects-the-wait-and-defined-busy-controls
                                   (pre ,pre) (partial ,partial)
                                   (wait (nth 9 (s03-measured-paths *s03-packet-inputs* ,pre))) (length (len ,old-tape)))
                        s03-the-related-cached-and-tape-lengths-provide-defined-physical-counter-words
                        (:instance s03-a-released-parser-clock-has-defined-inputs-from-related-saved-packet-and-serializer-state
                                   (pins pin) (common ,common) (cursor tx-cursor) (tx nil))
                        (:instance stories260k-fit03-the-physical-cancel-contact-is-the-clear-decision-from-the-binary-uart-history
                                   (pins pin) (common ,common) (physical-wait ,wait)
                                   (core-busy 1) (sampler-busy 0) (done 0) (winner 0)))
                  :in-theory (union-theories '(acl2::s03-reference-settings-deadline-p
                                               s03-service-command-state-matches-reference-p
                                               car-cons (:e bitp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-configured-uncancelled-working-clock-keeps-the-saved-command-components-related
         (implies (and ,@boundary ,@header)
           (and (s03-service-command-state-matches-reference-p ,next ,reference)
                (s03-saved-parser-fields-defined-p ,next)
                (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator ,next))
                (acl2::s03-reference-settings-deadline-p ,reference)))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-the-released-working-clock-maintains-the-related-defined-parser-and-settings-deadline
                                   (rom ,rom))
                        (:instance stories260k-fit03-the-physical-cached-and-tape-length-counters-retain-the-reference-lengths-during-work
                                   (rom ,rom) (physical-wait ,wait))
                        (:instance stories260k-fit03-a-released-working-clock-preserves-the-saved-tape-and-the-instantiated-seed-generator
                                   (rom ,rom) (pins pin))
                        (:instance s03-a-released-pin-preserves-source-and-reference-receiver-alignment-during-every-command
                                   (rom ,rom) (pins pin) (common ,common))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins pin) (common ,common)))
                  :in-theory (union-theories '(s03-service-command-state-matches-reference-p (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-an-uncancelled-working-pin-preserves-the-complete-saved-command-state-and-parser
         (implies (and ,@boundary)
           (and ,@header
                (s03-service-command-state-matches-reference-p ,next ,reference)
                (s03-saved-parser-fields-defined-p ,next)
                (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator ,next))
                (acl2::s03-reference-settings-deadline-p ,reference)))
         :hints (("Goal"
                  :use (s03-related-working-command-state-supplies-the-actual-physical-parser-premises
                        s03-the-configured-uncancelled-working-clock-keeps-the-saved-command-components-related)
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t))))))
