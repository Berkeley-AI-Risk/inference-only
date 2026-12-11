(in-package "SV")
(include-book "source-sampler-effect-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-gap-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-reconstruct"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-reference-rom"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampled-reference/sampled/service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-a-known-unsigned-lookup-register-decodes-to-its-saved-value
  (implies (and (posp width) (unsigned-byte-p width value))
    (equal (s260-pin-word value width nil) value))
  :hints (("Goal"
           :in-theory (enable s260-pin-word 4vec-part-select 4vec-rsh 4vec-shift-core
                              4vec-zero-ext 4vec 2vec-p 2vec->val 4vec->upper 4vec->lower
                              acl2::loghead-identity)))))

(local (defthmd s03-sampler-lookup-difference-and-row-are-natural
  (implies (unsigned-byte-p width word)
    (and (natp word) (equal (nfix word) word)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p nfix)))))

(local (defthmd s03-the-observed-lookup-address-is-the-reference-shift
  (equal (logtail 8 difference) (ash difference -8))
  :hints (("Goal" :in-theory (enable logtail ash floor)))))

(defund s03-reference-sampler-lookup-word (difference)
  (let ((address (ash (nfix difference) -8)))
    (if (< address 4096)
        (acl2::tp-read (list :rom :exp 0 0 address) nil acl2::*s14-trained-rom* nil)
      0)))

(local (defthmd s03-clock-mass-register-is-at-position-ten
  (equal (nth 10 saved) (caddr (cddddr (cddddr saved))))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-local-configured-lookup-clock-stores-the-exact-reference-mass-word
  (b* ((difference (nth 6 before))
       (after (s03-sampler-local-clock before (list 1 0 0 seed 0 index payload)
                                      acl2::*s03-packed-sampling-image*))
       (word (s03-reference-sampler-lookup-word difference)))
    (implies (and (equal (len before) 18) (equal (car before) 3) (unsigned-byte-p 40 difference))
      (and (equal (nth 10 after) word) (unsigned-byte-p 31 word))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-local-sampler-clock-reads-the-reference-mass-table
                            (saved before) (score payload))
                 (:instance s03-the-sample-table-word-at-each-in-range-address-is-the-trained-reference-rom-read
                            (index (ash (nth 6 before) -8)))
                 (:instance s03-lookup-index-fits-on-the-uncut-path (difference (nth 6 before)))
                 (:instance s03-sampler-lookup-difference-and-row-are-natural (width 40) (word (nth 6 before))))
           :in-theory (union-theories '(s03-reference-sampler-lookup-word s03-select-sampler-field-expressions
                                        s03-clock-mass-register-is-at-position-ten
                                        member-equal car-cons cdr-cons cons-equal (:e equal) (:e unsigned-byte-p))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-lookup-effect-is-the-checkpoint-row-address-and-stored-mass
  (b* ((address (ash difference -8)))
    (implies (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                  (equal (s03-sampler-effect-word "phase" 4 nil pre) 3)
                  (equal (s03-sampler-effect-word "row" 9 nil pre) row)
                  (equal (s03-sampler-effect-word "difference" 40 nil pre) difference)
                  (natp difference)
                  (equal (s03-sampler-effect-word "mass" 31 nil post) (s03-reference-sampler-lookup-word difference)))
      (equal (s03-observed-sampler-phase-effects pre post owner)
             (list (list (if (< address 4096) :mass-lookup :mass-tail) owner row address
                         (s03-reference-sampler-lookup-word difference))))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-observed-sampler-phase-effects
                                        s03-the-observed-lookup-address-is-the-reference-shift (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-reference-lookup-clock-records-the-row-address-and-value
  (b* ((row (acl2::tp-get :row reference))
       (difference (acl2::tp-get :difference reference))
       (address (ash difference -8)))
    (implies (and (equal (acl2::tp-get :phase reference) :lookup)
                  (unsigned-byte-p 9 row) (unsigned-byte-p 40 difference))
      (equal (mv-nth 1 (acl2::ts-sample-clock acl2::*s14-trained-rom* reference))
             (list (list (if (< address 4096) :mass-lookup :mass-tail)
                         (acl2::tp-get :owner reference) row address (s03-reference-sampler-lookup-word difference))))))
  :hints (("Goal"
           :use ((:instance s03-sampler-lookup-difference-and-row-are-natural
                            (width 9) (word (acl2::tp-get :row reference)))
                 (:instance s03-sampler-lookup-difference-and-row-are-natural
                            (width 40) (word (acl2::tp-get :difference reference))))
           :in-theory (union-theories '(acl2::ts-sample-clock s03-reference-sampler-lookup-word
                                        car-cons cdr-cons nth mv-nth member-equal
                                        (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))))))

(defthmd s03-observed-sampler-mass-lookup-matches-the-reference-at-the-saved-difference
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv next pre post) (s03-work-edge env))
       (before (s03-service-sampler-state prior))
       (after (s03-service-sampler-state next))
       (row (acl2::tp-get :row reference))
       (difference (acl2::tp-get :difference reference))
       (word (s03-reference-sampler-lookup-word difference)))
    (implies (and (equal (acl2::tp-get :phase reference) :lookup)
                  (unsigned-byte-p 9 row) (unsigned-byte-p 40 difference)
                  (equal (car before) 3) (equal (nth 1 before) row) (equal (nth 6 before) difference)
                  (equal (s03-measured-paths *s03-sampler-service-paths* pre) (list 1 0 0 seed 0 index payload)))
      (and (equal (nth 10 after) word)
           (equal (s03-observed-sampler-phase-effects pre post (acl2::tp-get :owner reference))
                  (mv-nth 1 (acl2::ts-sample-clock acl2::*s14-trained-rom* reference))))))
  :hints (("Goal"
           :use ((:instance s03-expanded-work-edge-exposes-the-exact-sampler-clock-and-both-register-vectors
                            (common (s260-source-configuration)))
                 (:instance s03-saved-sampler-state-is-a-complete-register-list (env prior))
                 (:instance s03-released-sampler-input-vector-gives-the-observed-control-pins
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))
                            (score payload))
                 (:instance s03-local-configured-lookup-clock-stores-the-exact-reference-mass-word
                            (before (s03-service-sampler-state prior)))
                 (:instance s03-reference-lookup-clock-records-the-row-address-and-value)
                 (:instance s03-sampler-lookup-difference-and-row-are-natural
                            (width 40) (word (acl2::tp-get :difference reference)))
                 (:instance s03-an-observed-sampler-word-decodes-the-corresponding-saved-word
                            (observation (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))
                            (saved (s03-service-sampler-state prior)) (name "phase") (width 4) (signedp nil) (index 0))
                 (:instance s03-an-observed-sampler-word-decodes-the-corresponding-saved-word
                            (observation (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))
                            (saved (s03-service-sampler-state prior)) (name "row") (width 9) (signedp nil) (index 1))
                 (:instance s03-an-observed-sampler-word-decodes-the-corresponding-saved-word
                            (observation (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))
                            (saved (s03-service-sampler-state prior)) (name "difference") (width 40) (signedp nil) (index 6))
                 (:instance s03-an-observed-sampler-word-decodes-the-corresponding-saved-word
                            (observation (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))
                            (saved (s03-service-sampler-state
                                    (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration))))))
                            (name "mass") (width 31) (signedp nil) (index 10))
                 (:instance s03-lookup-effect-is-the-checkpoint-row-address-and-stored-mass
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))
                            (post (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))
                            (row (acl2::tp-get :row reference)) (difference (acl2::tp-get :difference reference))
                            (owner (acl2::tp-get :owner reference))))
           :in-theory (union-theories '(s03-a-known-unsigned-lookup-register-decodes-to-its-saved-value
                                        (:e s260-pin-word) (:e posp) (:e len) (:e nth) (:e cons) (:e equal)
                                        nth (:e zp) (:e binary-+) (:e <) (:e natp))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
