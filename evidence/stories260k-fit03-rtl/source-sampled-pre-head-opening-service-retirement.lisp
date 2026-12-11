(in-package "SV")
(include-book "source-sampled-pre-head-opening-source-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-retirement-service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-fast-retirement-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-active-transaction-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthm s03-an-opening-transaction-result-is-its-fourth-field
  (equal (nth 3 transaction) (cadddr transaction))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-the-openings-take-their-reference-slot-length-from-the-active-access-table
  (b* ((rom (acl2::stories260k-fixed-rom))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (op (car (acl2::s03-sampled-decoded-transaction rom sampled))))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (< pc 98))
      (and (equal (acl2::tp-get :age sampled) 0) (acl2::s03-sampled-latched-transaction-matches-p rom sampled)
           (equal (acl2::tp-slot op) (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 128 8)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-sampled-reference-active-instruction-and-clock-match-the-pre-head-access-table
                            (rom (acl2::stories260k-fixed-rom)) (age 0)))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p acl2::s03-sampled-decoded-transaction
                                        acl2::tp-transaction car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-released-issue-clock-and-hold-prefix-compose-at-the-physical-issue-successor
  (b* ((env (s03-source-edge-environment prior pin common))
       ((mv next pre &) (s03-work-edge env)))
    (implies (and (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s03-released-uncancelled-core-pin-prefix-p hold-pins next common))
      (and (s03-released-uncancelled-core-pin-prefix-p (cons pin hold-pins) prior common)
           (equal (s03-service-state-after-pins (cons pin hold-pins) prior common)
                  (s03-service-state-after-pins hold-pins next common)))))
  :hints (("Goal"
           :use ((:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins pin)))
           :expand ((s03-released-uncancelled-core-pin-prefix-p (cons pin hold-pins) prior common)
                    (s03-service-state-after-pins (cons pin hold-pins) prior common))
           :in-theory (union-theories '(car-cons cdr-cons (:e consp) endp) (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (fetch-env `(s03-source-edge-environment prior fetch-pin ,common))
       (fetch `(mv-nth 1 (s03-work-edge ,fetch-env)))
       (fetched `(mv-nth 0 (s03-work-edge ,fetch-env)))
       (wait-env `(s03-source-edge-environment ,fetched wait-pin ,common))
       (wait `(mv-nth 1 (s03-work-edge ,wait-env)))
       (waited `(mv-nth 0 (s03-work-edge ,wait-env)))
       (issue-env `(s03-source-edge-environment ,waited issue-pin ,common))
       (issue `(mv-nth 1 (s03-work-edge ,issue-env)))
       (issued `(mv-nth 0 (s03-work-edge ,issue-env)))
       (work '(cons issue-pin hold-pins))
       (held `(s03-service-state-after-pins hold-pins ,issued ,common))
       (retire-env `(s03-source-edge-environment ,held retire-pin ,common))
       (retirement `(mv-nth 1 (s03-work-edge ,retire-env)))
       (next `(mv-nth 0 (s03-work-edge ,retire-env)))
       (prefix '(list* fetch-pin wait-pin issue-pin hold-pins))
       (before `(acl2::s03-sampled-reference-after-pins ,prefix edge ,rom sampled))
       (retire-edge '(+ 7 edge))
       (reference `(acl2::ts-cycle retire-pin ,retire-edge ,rom ,before))
       (ref-next `(mv-nth 0 ,reference))
       (observation `(s03-observe-sampled-source-edge ,held retire-pin ,retire-edge ghost))
       (record `(mv-nth 1 ,observation))
       (ghost-next `(mv-nth 2 ,observation))
       (entry '(list 1 0 pc 0 i j k ell pos limit))
       (end '(list 1 0 pc 7 i j k ell pos limit))
       (next-marks `(acl2::s03-reference-clock-scratch-marks ,rom ,before marks))
       (cache `(acl2::m5d-cache-shadow-step ,rom retire-greedy retire-shadow retire-dirty))
       (greedy-next `(mv-nth 0 (acl2::tp-engine ,rom retire-greedy)))
       (before-value `(cadddr (acl2::s03-sampled-decoded-transaction ,rom ,before)))
       (original-value `(cadddr (acl2::s03-sampled-decoded-transaction ,rom sampled)))
       (configured `(mv-nth 1 (s03-configured-source-edge ,held retire-pin ,common)))
       (tx-next `(s14-uart-ghost-next (s03-saved-transmitter ,held) tx-cursor
                                       (s03-reference-transmit-word (s03-transmit-command ,retirement))))
       (starting
        `((s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
          (s14-progress-domain ,entry) (equal (s03-pre-head-saved-cursor prior) ,entry)
          (consp (acl2::tp-get :plan sampled)) (not (acl2::tp-get :tx sampled))
          (natp pc) (unsigned-byte-p 1 pc) (< pc 98) (natp pos)
          (equal j 0) (equal k 0) (equal ell 0) (implies (equal pc 0) (equal i 0))
          (s03-typed-sampler-registers-p (s03-service-sampler-state prior))
          (equal (car (s03-service-sampler-state prior)) 0)
          (s03-saved-tape-matches-logical-tape-p (acl2::tp-get :tape sampled) prior)
          (not (member-equal (car (s14-progress-decode pc pos)) '(9 11)))
          (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
          (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
          (equal (car fetch-pin) 1) (bitp (cadr fetch-pin)) (equal (s03-head-contact "cancel" ,fetch) 0)
          (equal (car wait-pin) 1) (bitp (cadr wait-pin)) (equal (s03-head-contact "cancel" ,wait) 0)
          (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" ,issue) 0)
          (true-listp hold-pins) (equal (len hold-pins) 4)
          (s03-released-uncancelled-core-pin-prefix-p hold-pins ,issued ,common)
          (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,prefix edge ,rom sampled)))
       (retiring
        `((s03-sampled-pre-head-memory-matches-p ,held ,rom ,before retire-greedy tail retire-shadow retire-dirty marks)
          (s03-all-marked-scalars-agree-p ,held (acl2::tp-get :ram ,before) marks)
          (s14-progress-domain ,end) (equal (s03-pre-head-saved-cursor ,held) ,end)
          (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider ,held))
          (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root ,held))
          (s03-typed-sampler-registers-p (s03-service-sampler-state ,held))
          (equal (car (s03-service-sampler-state ,held)) 0)
          (equal (car retire-pin) 1) (bitp (cadr retire-pin))
          (not (acl2::s03-sampled-reference-receives-clear-p ,before))
          (equal (car ghost) (acl2::tp-get :owner ,before))
          (s14-rxp (s03-receiver-state ,held))
          (equal (s14-rx-decode (s03-receiver-state ,held)) (acl2::tp-get :rx ,before))
          (s03-physical-packet-header-state-p ,configured (acl2::tp-get :partial ,before)
            physical-wait (len (acl2::tp-get :tape ,before)) 1 0 0 winner)
          (implies (equal (cadr (acl2::tp-get :partial ,before)) 3)
            (equal physical-wait (acl2::tp-get :wait ,before)))
          (s03-saved-transmit-state-matches-reference-p ,held tx-cursor nil))))
    `(progn
       (local (defthmd s03-seven-released-reference-opening-clocks-carry-the-original-value-to-retirement
         (implies (and ,@starting)
           (and (equal (acl2::tp-get :age ,before) 7)
                (equal ,before-value ,original-value)
                (consp (acl2::tp-get :plan ,before)) (not (acl2::tp-get :tx ,before))
                (acl2::m5dp-token-list-p (acl2::tp-get :tape ,before))))
         :hints (("Goal"
                  :use (s03-the-openings-take-their-reference-slot-length-from-the-active-access-table
                        (:instance acl2::s03-a-released-reference-prefix-keeps-its-active-transaction-until-the-retirement-clock
                                   (acl2::pins ,prefix) (acl2::edge edge) (acl2::rom ,rom) (acl2::s sampled)))
                  :in-theory (union-theories '(len car-cons cdr-cons
                                               (:e natp) (:e equal) (:e <) (:e zp) (:e binary-+) (:e unary--))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-measured-opening-slot-supplies-the-physical-retirement-premises
         (implies (and ,@starting ,@retiring (equal ,before-value ,original-value))
           (and (equal (s03-head-contact "result" ,retirement) (loghead 64 ,before-value))
                (equal (s03-measured-paths *s03-head-fault-output-paths* ,retirement) '(0 0))
                (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root ,next))
                (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider ,next))))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-the-released-opening-source-slot-retires-its-exact-sampled-reference-result
                                   (lane i) (work ,work))
                        (:instance s03-a-released-issue-clock-and-hold-prefix-compose-at-the-physical-issue-successor
                                   (prior ,waited) (pin issue-pin) (common ,common))
                        (:instance s03-noniterative-retirement-has-quiet-fault-checks-and-leaves-both-engines-idle
                                   (prior ,held) (pin retire-pin))
                        (:instance stories260k-fit03-the-physical-cancel-contact-is-the-clear-decision-from-the-binary-uart-history
                                   (prior ,held) (pins retire-pin) (common ,common) (sampled ,before)
                                   (core-busy 1) (sampler-busy 0) (done 0)))
                  :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p
                                               len car-cons cdr-cons (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-released-opening-slot-matches-the-sampled-service-retirement
         (implies (and ,@starting ,@retiring)
           (and (s03-sampled-clock-record-agrees-p ,rom ,record ,ref-next (mv-nth 1 ,reference) (mv-nth 2 ,reference))
                (s03-sampled-pre-head-memory-matches-p ,next ,rom ,ref-next ,greedy-next tail
                                                      (car ,cache) (cadr ,cache) ,next-marks)
                (s03-all-marked-scalars-agree-p ,next (acl2::tp-get :ram ,ref-next) ,next-marks)
                (equal (s03-service-sampler-state ,next) (s03-service-sampler-state ,held))
                (s14-rxp (s03-receiver-state ,next))
                (equal (s14-rx-decode (s03-receiver-state ,next)) (acl2::tp-get :rx ,ref-next))
                (s03-saved-transmit-state-matches-reference-p ,next ,tx-next nil)
                (not (acl2::tp-get :tx ,ref-next))
                (equal (car ,ghost-next) (acl2::tp-get :owner ,ref-next))))
         :hints (("Goal"
                  :use (s03-seven-released-reference-opening-clocks-carry-the-original-value-to-retirement
                        s03-the-measured-opening-slot-supplies-the-physical-retirement-premises
                        (:instance stories260k-fit03-a-correct-pre-head-retirement-matches-its-service-write-and-preserves-the-working-state
                                   (prior ,held) (pin retire-pin) (edge ,retire-edge) (sampled ,before)
                                   (greedy retire-greedy) (shadow retire-shadow) (dirty retire-dirty) (age 7)))
                  :in-theory (union-theories '(s03-an-opening-transaction-result-is-its-fourth-field (:e equal)
                                               (:e member-equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
