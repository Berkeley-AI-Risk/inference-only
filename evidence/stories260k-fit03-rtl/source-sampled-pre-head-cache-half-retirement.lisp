(in-package "SV")
(include-book "source-pre-head-cache-observed-half-write"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-cache-retirement-width"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-retirement-destination"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-issue-address-round-trip"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-rom/native-rom" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defun s03-cache-write-sites-agree-with-the-numbered-destination-p (count)
  (if (zp count) t
    (let* ((pc (1- count))
           (destination-bank (caadr (nth pc *s14-pc-insns*))))
      (and (equal (eq destination-bank :kc) (equal pc 38))
           (equal (eq destination-bank :vc) (equal pc 39))
           (s03-cache-write-sites-agree-with-the-numbered-destination-p pc))))))

(local (defthmd s03-checking-the-cache-write-sites-covers-each-smaller-instruction
  (implies (and (natp pc) (< pc (nfix count)) (s03-cache-write-sites-agree-with-the-numbered-destination-p count))
    (let ((bank (caadr (nth pc *s14-pc-insns*))))
      (and (equal (eq bank :kc) (equal pc 38))
           (equal (eq bank :vc) (equal pc 39)))))
  :hints (("Goal"
           :induct (s03-cache-write-sites-agree-with-the-numbered-destination-p count)
           :in-theory (enable s03-cache-write-sites-agree-with-the-numbered-destination-p)))))

(local (defthmd s03-only-the-two-cache-copy-instructions-name-a-cache-write-destination
  (implies (and (natp pc) (< pc 98) (member-equal bank '(:kc :vc)))
    (iff (equal bank (caadr (nth pc *s14-pc-insns*)))
         (equal pc (if (eq bank :kc) 38 39))))
  :hints (("Goal"
           :use ((:instance s03-checking-the-cache-write-sites-covers-each-smaller-instruction (count 98)))
           :in-theory (union-theories '(member-equal iff (:e equal) (:e nfix)
                                        (:e s03-cache-write-sites-agree-with-the-numbered-destination-p))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-both-fitted-cache-retirement-sites-have-a-numbered-address-port
  (implies (member-equal pc '(38 39))
    (s03-pre-head-issue-write-path pc))
  :hints (("Goal"
           :in-theory (union-theories '(member-equal (:e s03-pre-head-issue-write-path) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-released-cache-retirement-half-reports-only-its-selected-sampled-reference-write
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (rom (acl2::stories260k-fixed-rom))
       (transaction (acl2::s03-sampled-decoded-transaction rom sampled))
       (dst (nth 2 transaction))
       (value (nth 3 transaction))
       (unit (if (eq bank :kc) "kc_mem_bank" "vc_mem_bank")))
    (implies (and (member-equal bank '(:kc :vc)) (bitp half)
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7))
                  (equal (s03-head-contact "result" pre) (loghead 64 value)))
      (equal (s260-kv-half-row bank unit half t observed-pre observed-post)
             (if (and (equal bank (car dst)) (equal half (acl2::logbit 14 (s14-flat-address dst))))
                 (list (list bank dst value)) nil))))
  :hints (("Goal"
           :use (s03-only-the-two-cache-copy-instructions-name-a-cache-write-destination
                 s03-both-fitted-cache-retirement-sites-have-a-numbered-address-port
                 (:instance s03-a-reached-pre-head-sampled-write-uses-the-numbered-address-and-its-observer-bank
                            (rom (acl2::stories260k-fixed-rom)))
                 s03-the-numbered-reference-destination-fits-its-physical-issue-address-layout
                 (:instance s03-a-reference-destination-in-the-observer-layout-round-trips-through-the-issue-address
                            (dst (nth 2 (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled)))
                            (path (s03-pre-head-issue-write-path pc)))
                 (:instance s03-the-reached-sampled-cache-copy-stores-its-signed-sixteen-bit-key-or-value
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance stories260k-fit03-the-released-pre-head-cache-ports-read-and-write-exactly-the-decoded-sites-and-addresses
                            (common (s260-source-configuration)))
                 (:instance s03-the-observed-physical-cache-half-reports-its-exact-source-address-and-signed-value
                            (pins pin)
                            (value (nth 3 (acl2::s03-sampled-decoded-transaction
                                            (acl2::stories260k-fixed-rom) sampled)))))
           :cases ((equal pc 38) (equal pc 39))
           :in-theory (set-difference-theories
                        (union-theories '(s03-cache-plane-half-enabled s03-pre-head-cache-reference-address
                                          member-equal iff nth car-cons cdr-cons (:e zp) (:e binary-+)
                                          (:e bitp) (:e natp) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
