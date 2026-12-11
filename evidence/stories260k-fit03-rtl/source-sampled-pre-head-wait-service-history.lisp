(in-package "SV")
(include-book "source-sampled-pre-head-wait-read-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-ordinary-issue-roles"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-service-transport"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-intake-service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-identical-observed-read-batches-satisfy-the-v2-read-matcher
  (implies (acl2::tp-v2-read-batch-p effects)
    (acl2::tp-v2-match-reads effects effects seen))
  :hints (("Goal" :induct (acl2::tp-v2-match-reads effects effects seen)
           :in-theory (enable acl2::tp-v2-read-batch-p acl2::tp-v2-match-reads)))))

(local (defthmd s03-identical-wait-effects-satisfy-the-v2-effect-matcher
  (acl2::tp-v2-effects-okp effects effects)
  :hints (("Goal"
           :use ((:instance s03-identical-observed-read-batches-satisfy-the-v2-read-matcher (seen nil)))
           :in-theory (union-theories '(acl2::tp-v2-effects-okp) (theory 'minimal-theory))))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pin ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (configured `(mv-nth 1 (s03-configured-source-edge prior pin ,common)))
       (cursor '(list 1 0 pc 1 i j k ell pos limit))
       (tx `(acl2::s03-sampled-decoded-transaction ,rom sampled))
       (owner '(acl2::tp-get :owner sampled))
       (indexed '(member-equal pc '(1 48 76)))
       (bank '(if (equal pc 1) :weights :exp))
       (roles '(cadr (nth pc *s260-mux-roles*)))
       (direct-roles '(s03-reference-template-read-roles (cddr (nth pc *s14-pc-insns*))))
       (direct-args `(s03-sampled-direct-fetch-arguments ,tx))
       (expected `(mv-nth 1 (acl2::ts-core-clock ,rom sampled)))
       (observed '(mv-nth 1 (s03-observed-core-edge prior pin (car ghost) (cadr ghost))))
       (service '(s03-observe-sampled-source-edge prior pin edge ghost))
       (record `(mv-nth 1 ,service))
       (ghost-next `(mv-nth 2 ,service))
       (ts-cycle `(acl2::ts-cycle pin edge ,rom sampled))
       (reference-next `(mv-nth 0 ,ts-cycle))
       (partial '(acl2::tp-get :partial sampled))
       (wait '(acl2::tp-get :wait sampled))
       (length '(len (acl2::tp-get :tape sampled)))
       (receiver '(s03-receiver-state prior))
       (header `(s03-physical-packet-header-state-p ,configured ,partial physical-wait ,length 1 0 0 winner))
       (core-hyp
        `((s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
          (s14-progress-domain ,cursor) (equal (s03-pre-head-saved-cursor prior) ,cursor)
          (natp pc) (< pc 98) (consp (acl2::tp-get :plan sampled))
          (equal (car (s03-service-sampler-state prior)) 0)
          (equal (car pin) 1) (bitp (cadr pin))
          (equal (car ghost) ,owner) (equal ,observed ,expected)))
       (uart-hyp
        `(,header (implies (equal (cadr ,partial) 3) (equal physical-wait ,wait))
          (s14-rxp ,receiver) (equal (s14-rx-decode ,receiver) (acl2::tp-get :rx sampled))
          (not (acl2::tp-get :tx sampled)) (not (acl2::s03-sampled-reference-receives-clear-p sampled))))
       (history-hyp
        `((s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
          (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
          (alistp (cadr ghost))
          (implies ,indexed (not (assoc-eq ,bank (cadr ghost))))
          (s03-operand-roles-read-their-numbered-reference-arguments-p ,direct-roles ,direct-args (cadr ghost)))))
    `(progn
       (local (defthmd s03-the-reference-age-one-wait-retains-the-transaction-and-owner-after-uart
         (implies (and ,@core-hyp
                       (not (acl2::tp-get :tx sampled)) (not (acl2::s03-sampled-reference-receives-clear-p sampled)))
           (and (equal (acl2::tp-get :owner ,reference-next) ,owner)
                (equal (acl2::s03-sampled-decoded-transaction ,rom ,reference-next) ,tx)))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-the-sampled-reference-active-instruction-and-clock-match-the-pre-head-access-table
                                   (rom ,rom) (age 1))
                        (:instance acl2::s03-before-issue-the-released-reference-service-retains-the-decoded-transaction-and-owner
                                   (acl2::rom ,rom) (acl2::s sampled) (acl2::edge edge) (acl2::pins pin)))
                  :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p (:e member-equal) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-an-uncancelled-measured-wait-saves-the-complete-current-issue-operands
         (implies (and ,@core-hyp ,@history-hyp ,header (equal (s03-head-contact "cancel" ,pre) 0))
           (and (equal (car ,ghost-next) ,owner)
                (s03-operand-roles-read-their-numbered-reference-arguments-p ,roles (cadr ,tx) (cadr ,ghost-next))))
         :hints (("Goal"
                  :cases (,indexed)
                  :use ((:instance s03-the-indexed-wait-clock-saves-the-complete-ordered-reference-operands-for-issue
                                   (partial ,partial) (wait physical-wait) (length ,length))
                        (:instance s03-an-ordinary-wait-clock-keeps-the-owner-and-direct-fetch-history
                                   (partial ,partial) (wait physical-wait) (length ,length))
                        (:instance s03-an-ordinary-pre-head-instruction-uses-all-and-only-the-direct-fetch-operands
                                   (rom ,rom) (age 1)))
                  :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-wait-service-clock-matches-and-saves-the-successor-issue-operands
         (implies (and ,@core-hyp ,@uart-hyp ,@history-hyp
                       (s03-saved-transmit-state-matches-reference-p prior tx-cursor nil))
           (and (s03-sampled-clock-record-agrees-p ,rom ,record ,reference-next (mv-nth 1 ,ts-cycle) (mv-nth 2 ,ts-cycle))
                (equal (car ,ghost-next) (acl2::tp-get :owner ,reference-next))
                (s03-operand-roles-read-their-numbered-reference-arguments-p
                  ,roles (cadr (acl2::s03-sampled-decoded-transaction ,rom ,reference-next)) (cadr ,ghost-next))))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-the-physical-cancel-contact-is-the-clear-decision-from-the-binary-uart-history
                                   (pins pin) (common ,common) (core-busy 1) (sampler-busy 0) (done 0))
                        (:instance stories260k-fit03-an-active-pre-head-service-clock-with-matched-core-effects-matches-its-service-record
                                   (pins pin) (rom ,rom) (age 1))
                        (:instance s03-identical-wait-effects-satisfy-the-v2-effect-matcher (effects ,expected))
                        s03-the-reference-age-one-wait-retains-the-transaction-and-owner-after-uart
                        s03-an-uncancelled-measured-wait-saves-the-complete-current-issue-operands)
                  :in-theory (union-theories '((:e equal) (:e <)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
