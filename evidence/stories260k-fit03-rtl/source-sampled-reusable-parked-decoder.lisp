(in-package "SV")
(include-book "source-sampled-reusable-parked-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parked-command-parser"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-quiet-decoder-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-sampled-idle-command-actions (reference)
  (b* ((tape (acl2::tp-get :tape reference))
       ((mv packet & &) (acl2::ts-parse (nth 6 (acl2::tp-get :rx reference))
                                        (acl2::tp-get :partial reference) (acl2::tp-get :wait reference))))
    (s03-reference-packet-command-effects packet (len tape) 0 0 0 0)))

(local (defthmd s03-the-parked-reference-counters-fit-the-physical-parser-width
  (implies (acl2::s03-sampled-tape-capacity-p reference)
    (and (unsigned-byte-p 8 (len (acl2::tp-get :tape reference)))
         (unsigned-byte-p 8 (nfix (acl2::tp-get :cached reference)))
         (<= (len (acl2::tp-get :tape reference)) 129)))
  :hints (("Goal"
           :in-theory (e/d (acl2::s03-sampled-tape-capacity-p unsigned-byte-p integer-range-p)
                           (acl2::tp-get nfix))
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pins ,common))
       (work `(mv-nth 1 (s03-work-edge ,env)))
       (configured `(mv-nth 1 (s03-configured-source-edge prior pins ,common)))
       (partial '(acl2::tp-get :partial reference))
       (wait '(nth 5 (s03-saved-parser-and-counters prior)))
       (actions '(s03-sampled-idle-command-actions reference))
       (contacts '("clear" "append_ok" "start" "seed_write"))
       (ports '("rst_n" "core_busy" "sample_busy" "done"))
       (header `(s03-physical-packet-header-state-p ,configured ,partial ,wait
                                                   (len (acl2::tp-get :tape reference)) 0 0 0 0))
       (base '((s03-reusable-sampled-parked-state-p prior ghost reference cursor rom)
               (equal (car pins) 1) (bitp (cadr pins)) (not (acl2::tp-get :tx reference)))))
    `(progn
       (local (defthmd s03-an-idle-parser-header-projects-the-release-and-inactive-computation-ports
         (implies (s03-physical-packet-header-state-p pre partial wait length 0 0 0 0)
           (equal (s03-measured-paths ',ports pre) '(1 0 0 0)))
         :hints (("Goal"
                  :in-theory (union-theories '(s03-physical-packet-header-state-p s03-measured-paths
                                               cons-equal car-cons cdr-cons (:e endp) (:e svar))
                                             (theory 'minimal-theory))
                  :do-not-induct t))))
       (local (defthmd s03-the-decoder-actions-include-exactly-the-four-physical-command-strobes
         (let ((actions (s03-packet-observable-effects (s03-measured-paths *s03-packet-output-paths* pre))))
           (equal (list (nth 1 actions) (nth 2 actions) (nth 3 actions) (nth 4 actions))
                  (s03-measured-paths ',contacts pre)))
         :hints (("Goal"
                  :in-theory (union-theories '(s03-packet-observable-effects s03-measured-paths take binary-append nth
                                               cons-equal car-cons cdr-cons (:e equal) (:e endp) (:e zp) (:e binary-+) (:e svar))
                                             (theory 'minimal-theory))
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-related-parked-clock-derives-the-physical-parser-and-all-decoded-command-strobes
         (implies (and ,@base)
           (and ,header
                (s03-parser-inputs-defined-at-clock-p ,configured)
                (s260-binding-agrees-p *s03-parked-issue-busy-bindings* ,env)
                (implies (equal (cadr ,partial) 3) (equal ,wait (acl2::tp-get :wait reference)))
                (equal (s03-measured-paths ',ports ,work) '(1 0 0 0))
                (equal (s03-measured-paths ',contacts ,work)
                       (list (nth 1 ,actions) (nth 2 ,actions) (nth 3 ,actions) (nth 4 ,actions)))))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-a-released-parked-command-clock-derives-the-actual-idle-parser-header
                                   (pin pins))
                        s03-the-parked-reference-counters-fit-the-physical-parser-width
                        (:instance s03-an-idle-parser-header-projects-the-release-and-inactive-computation-ports
                                   (pre ,configured) (partial ,partial) (wait ,wait) (length (len (acl2::tp-get :tape reference))))
                        (:instance s03-a-released-parser-clock-has-defined-inputs-from-related-saved-packet-and-serializer-state
                                   (common ,common) (tx nil))
                        (:instance s03-the-physical-packet-clock-matches-reference-actions-with-the-wait-invariant-only-for-settings
                                   (common ,common) (partial ,partial) (physical-wait ,wait)
                                   (reference-wait (acl2::tp-get :wait reference)) (length (len (acl2::tp-get :tape reference)))
                                   (core-busy 0) (sampler-busy 0) (done 0) (winner 0))
                        (:instance s03-the-decoder-actions-include-exactly-the-four-physical-command-strobes (pre ,work))
                        (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                                   (paths ',ports) (env ,env))
                        (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                                   (paths *s03-packet-output-paths*) (env ,env)))
                  :in-theory (union-theories '(s03-reusable-sampled-parked-state-p s03-sampled-parked-command-state-p
                                               s03-service-command-state-matches-reference-p s03-configured-source-edge
                                               s03-sampled-idle-command-actions s03-measured-paths s260-pin cons-equal
                                               car-cons cdr-cons (:e s03-known-measured-paths-p) (:e bitp) (:e endp)
                                               (:e svar) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
