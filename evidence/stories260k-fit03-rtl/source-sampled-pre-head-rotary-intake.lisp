(in-package "SV")
(include-book "source-pre-head-rotary-active-control"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-configured-rotary-read"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-rotary-issue"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-intake-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-a-reached-rotary-site-is-a-pre-head-program-counter
  (implies (s03-rotary-site-operand pc) (< pc 98))
  :hints (("Goal" :in-theory (enable s03-rotary-site-operand)))))

(local (defthmd s03-the-rotary-entry-state-of-an-aligned-reference-cursor-is-in-the-fitted-domain
  (implies (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
    (s14-progress-domain (s03-pre-head-saved-cursor prior)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampled-source-cursor-aligned-p) (theory 'minimal-theory))))))

(local (defthmd s03-a-rotary-readback-becomes-the-next-clock-held-bypass-value
  (b* (((mv next & post) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((mv & next-pre &) (s03-work-edge (s03-source-edge-environment next next-pin common))))
    (equal (s03-measured-paths *s03-rotary-clock-output-paths* post)
           (s03-measured-paths *s03-rotary-clock-output-paths* next-pre)))
  :hints (("Goal"
           :use ((:instance s03-the-configured-rotary-bypass-output-is-carried-by-the-exact-source-clock (pins pin))
                 (:instance s03-the-configured-rotary-bypass-output-is-carried-by-the-exact-source-clock
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pin common))))
                            (pins next-pin)))
           :in-theory (theory 'minimal-theory)))))

(local (defthmd s03-the-measured-rotary-bypass-list-has-the-physical-cosine-value
  (equal (s03-measured-paths *s03-rotary-clock-output-paths* sample)
         (list (s03-head-contact "cos_q" sample)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s03-head-contact (:e svar) car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-holding-an-encoded-sixteen-bit-rotary-lane-preserves-its-bits
  (equal (4vec-concat 16 (loghead 16 word) 0) (loghead 16 word))
  :hints (("Goal"
           :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 2vec-p 2vec->val 4vec
                              bitops::loghead-of-loghead-2)))))

(local (defthmd s03-a-disabled-rotary-bypass-clock-preserves-a-previously-cropped-word
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       (old (s03-head-contact "cos_q" pre)))
    (implies (and (unsigned-byte-p 10 address)
                  (equal (svexlist-eval *s03-rotary-clock-input-equations* env)
                         (list 0 (ash address 4) old))
                  (equal old (loghead 16 word)))
      (equal (s03-head-contact "cos_q" post) (loghead 16 word))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-actual-configured-rotary-port-loads-the-signed-reference-word-or-holds
                            (enable 0) (pins pin) (ram nil) (tape nil)
                            (old (s03-head-contact "cos_q" (mv-nth 1 (s03-work-edge
                                 (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                 s03-holding-an-encoded-sixteen-bit-rotary-lane-preserves-its-bits)
           :in-theory (union-theories '(s03-the-measured-rotary-bypass-list-has-the-physical-cosine-value
                                        s03-head-contact 4vec-p-of-svex-env-lookup
                                        car-cons cdr-cons cons-equal (:e svar) (:e bitp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-released-fetch-wait-and-issue-clocks-retain-the-original-rotary-coordinate
  (b* ((common (s260-source-configuration))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (wait-cursor (list 1 0 pc 1 i j k ell pos limit))
       (issue-cursor (list 1 0 pc 2 i j k ell pos limit)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (s03-rotary-site-operand pc)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0))
      (and (s14-progress-domain wait-cursor) (equal (s03-pre-head-saved-cursor fetched) wait-cursor)
           (s14-progress-domain issue-cursor) (equal (s03-pre-head-saved-cursor waited) issue-cursor)
           (equal (s03-head-contact "pc" issue) pc))))
  :hints (("Goal"
           :use (s03-a-reached-rotary-site-is-a-pre-head-program-counter
                 (:instance stories260k-fit03-the-released-fetch-and-wait-clocks-advance-any-pre-head-instruction-without-an-engine-request
                            (age 0) (pin fetch-pin) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-the-released-fetch-and-wait-clocks-advance-any-pre-head-instruction-without-an-engine-request
                            (age 1) (pin wait-pin) (common (s260-source-configuration))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))))
                 (:instance s03-the-released-pre-head-fetch-uses-the-actual-saved-address-coordinates-and-live-bit
                            (age 2) (pin issue-pin) (common (s260-source-configuration))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))
                                      wait-pin (s260-source-configuration)))))))
           :in-theory (set-difference-theories
                       (union-theories '((:e member-equal) (:e binary-+) (:e equal)) (theory 'minimal-theory))
                       '(mv-nth))
           :do-not-induct t))))

(local (defthmd s03-a-released-rotary-intake-loads-and-holds-the-exact-trained-word-through-issue
  (b* ((common (s260-source-configuration))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (key (s03-rotary-reference-key pc i pos))
       (word (acl2::tp-read key ram (acl2::stories260k-fixed-rom) tape)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (s03-rotary-site-operand pc)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0))
      (and (signed-byte-p 16 word)
           (equal (s03-head-contact "pc" issue) pc)
           (equal (s03-head-contact "cos_q" issue) (loghead 16 word))
           (equal (s03-head-contact "sin_q" issue) (loghead 16 word)))))
  :hints (("Goal"
           :use (s03-the-released-fetch-wait-and-issue-clocks-retain-the-original-rotary-coordinate
                 (:instance s03-a-released-rotary-clock-uses-the-reached-tensor-address-and-holds-after-fetch
                            (age 0) (pin fetch-pin) (common (s260-source-configuration)))
                 (:instance s03-a-released-rotary-clock-uses-the-reached-tensor-address-and-holds-after-fetch
                            (age 1) (pin wait-pin) (common (s260-source-configuration))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))))
                 (:instance s03-a-released-rotary-clock-uses-the-reached-tensor-address-and-holds-after-fetch
                            (age 2) (pin issue-pin) (common (s260-source-configuration))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))
                                      wait-pin (s260-source-configuration))))))
                 (:instance stories260k-fit03-the-actual-configured-rotary-port-loads-the-signed-reference-word-or-holds
                            (enable 1) (address (s03-rotary-word-address pc i pos)) (pins fetch-pin)
                            (old (s03-head-contact "cos_q" (mv-nth 1 (s03-work-edge
                                   (s03-source-edge-environment prior fetch-pin (s260-source-configuration)))))))
                 (:instance s03-a-disabled-rotary-bypass-clock-preserves-a-previously-cropped-word
                            (address (s03-rotary-word-address pc i pos)) (pin wait-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration)))))
                            (word (acl2::tp-read (s03-rotary-reference-key pc i pos) ram
                                                (acl2::stories260k-fixed-rom) tape)))
                 (:instance s03-a-rotary-readback-becomes-the-next-clock-held-bypass-value
                            (pin fetch-pin) (next-pin wait-pin) (common (s260-source-configuration)))
                 (:instance s03-a-rotary-readback-becomes-the-next-clock-held-bypass-value
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration)))))
                            (pin wait-pin) (next-pin issue-pin) (common (s260-source-configuration))))
           :in-theory (set-difference-theories
                       (union-theories '(s03-the-measured-rotary-bypass-list-has-the-physical-cosine-value
                                         s03-holding-an-encoded-sixteen-bit-rotary-lane-preserves-its-bits
                                         s03-head-contact 4vec-p-of-svex-env-lookup
                                         (:e bitp) (:e equal) (:e svar) car-cons cdr-cons cons-equal)
                                       (theory 'minimal-theory))
                       '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthm stories260k-fit03-the-released-rotary-operand-read-and-issue-carry-the-exact-sampled-reference-word
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (site (s03-rotary-site-operand pc))
       (word (cadr (nth (car site) (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))))
    (implies (and site (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) entry) (consp (acl2::tp-get :plan sampled))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0))
      (and (signed-byte-p 16 word)
           (equal (nth (car site) (s03-measured-paths (s260-operand-outputs) issue)) (loghead 64 word)))))
  :hints (("Goal"
           :use ((:instance s03-the-rotary-entry-state-of-an-aligned-reference-cursor-is-in-the-fitted-domain
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-a-reached-pre-head-rotary-operand-is-the-sampled-read-of-its-exact-rom-key
                            (rom (acl2::stories260k-fixed-rom)) (age 0))
                 (:instance s03-a-released-rotary-intake-loads-and-holds-the-exact-trained-word-through-issue
                            (ram (acl2::tp-get :ram sampled)) (tape (acl2::tp-get :tape sampled)))
                 (:instance s03-the-numbered-rotary-issue-port-sign-extends-the-fetched-reference-word
                            (env (s03-source-edge-environment
                                   (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                     (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))
                                     wait-pin (s260-source-configuration)))) issue-pin (s260-source-configuration)))
                            (word (acl2::tp-read (s03-rotary-reference-key pc i pos) (acl2::tp-get :ram sampled)
                                                (acl2::stories260k-fixed-rom) (acl2::tp-get :tape sampled)))))
           :in-theory (union-theories '(car-cons cdr-cons (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
