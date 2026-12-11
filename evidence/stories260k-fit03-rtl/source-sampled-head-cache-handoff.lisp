(in-package "SV")
(include-book "source-sampled-head-cache-bit-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-launch-and-park"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-complete-head-command"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-head-cache-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/append" :dir :system))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (history '(append clear macs))
       (source `(s03-service-state-after-pins ,history prior ,common))
       (new-ref `(acl2::s03-sampled-reference-after-pins ,history edge ,rom sampled))
       (ram '(acl2::tp-get :ram sampled))
       (new-ram `(acl2::tp-get :ram ,new-ref))
       (cache-cursor '(list 1 0 0 0 0 0 0 0 cached cached))
       (witness `(s03-initialized-cache-matches-reference-p-witness ,cache-cursor ,source ,new-ram))
       (base `((natp edge) (acl2::tp-pins-p ,history) (equal (len clear) 4096) (equal (len macs) 262144)
               (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0))
               (equal (s03-core-saved-fault prior) 0) (equal (car (s03-service-sampler-state prior)) 0)
               (s03-head-command-state-p prior sampled cursor)
               (acl2::s03-reference-logit-clear-pin-state-p ,rom pos sampled)
               (equal (acl2::tp-get :index sampled) 0) (equal (acl2::tp-get :age sampled) 0)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,history edge ,rom sampled))))
    `(progn
       (local (defthmd s03-a-complete-related-head-preserves-the-agreement-of-any-required-cache-bit
         (implies (and ,@base (s03-pre-head-cache-logical-key-p key) (unsigned-byte-p 4 bit))
           (iff (s03-cache-bit-matches-reference-ram-p key bit ,source ,new-ram)
                (s03-cache-bit-matches-reference-ram-p key bit prior ,ram)))
         :hints (("Goal"
                  :use (stories260k-fit03-a-complete-related-binary-head-releases-every-real-clock-and-preserves-the-command-relation
                        (:instance stories260k-fit03-every-released-configured-head-prefix-preserves-every-physical-cache-data-bit
                                   (pins ,history) (bank (car key)) (address (s14-flat-address key)))
                        (:instance s03-a-logical-cache-key-fits-in-the-physical-address-and-its-bank-distinguishes-it (other key))
                        s03-a-logical-cache-key-reconstructs-from-its-four-coordinates
                        (:instance acl2::s03-the-completed-released-reference-head-preserves-every-key-and-value-cache-word
                                   (acl2::clear clear) (acl2::macs macs) (acl2::edge edge) (acl2::rom ,rom)
                                   (acl2::s sampled) (acl2::pos pos) (acl2::bank (car key)) (acl2::layer (nth 1 key))
                                   (acl2::position (nth 2 key)) (acl2::column (nth 3 key))))
                  :in-theory (union-theories '(s03-cache-bit-matches-reference-ram-p s03-pre-head-cache-logical-key-p
                                               acl2::len-of-append (:e s03-head-live-cursor-p) (:e s03-head-clocks-left)
                                               (:e binary-+) (:e member-equal) (:e <) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-actual-complete-related-head-keeps-physical-and-reference-cache-agreement
         (implies (and ,@base (s03-idle-cache-matches-reference-p cached prior ,ram))
           (s03-idle-cache-matches-reference-p cached ,source ,new-ram))
         :hints (("Goal"
                  :use ((:instance s03-a-complete-related-head-preserves-the-agreement-of-any-required-cache-bit
                                   (key (mv-nth 0 ,witness)) (bit (mv-nth 1 ,witness)))
                        (:instance s03-initialized-cache-matches-reference-p-necc
                                   (cursor ,cache-cursor) (saved prior) (ram ,ram)
                                   (key (mv-nth 0 ,witness)) (bit (mv-nth 1 ,witness))))
                  :expand ((s03-initialized-cache-matches-reference-p ,cache-cursor ,source ,new-ram))
                  :in-theory (union-theories '(s03-idle-cache-matches-reference-p) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
