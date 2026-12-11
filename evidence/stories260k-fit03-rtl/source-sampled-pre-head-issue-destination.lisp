(in-package "SV")
(include-book "source-pre-head-issue-flat-destination"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-issue-address-round-trip"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/env-ops" :dir :system))
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(local (defthmd s03-the-issue-observer-pc-is-the-physical-working-clock-pc
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post)))
    (equal (s260-core-pin "pc" observed-pre) (s03-head-contact "pc" pre)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-core-effect-probe-pair s260-core-pin s260-pin s03-head-contact
                                        svex-env-lookup-of-append svex-env-boundp-of-svex-alist-eval
                                        (:e svex-lookup) (:e svar) mv-nth car-cons cdr-cons (:e zp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-exact-sampled-reference-transaction-stores-its-resolved-destination
  (let ((decoded (acl2::s03-sampled-decoded-instruction sampled)))
    (equal (nth 2 (acl2::s03-sampled-decoded-transaction rom sampled))
           (acl2::tp-address (cadar decoded) (cadr decoded))))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::s03-sampled-decoded-transaction acl2::tp-transaction
                                        nth car-cons cdr-cons (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))))

(local (defun s03-the-numbered-issue-destinations-are-bank-templates-p (sites)
  (if (endp sites) t
    (and (consp (cadar sites))
         (s03-the-numbered-issue-destinations-are-bank-templates-p (cdr sites))))))

(local (defthmd s03-a-checked-instruction-table-has-a-bank-template-at-each-smaller-site
  (implies (and (natp pc) (< pc (len sites))
                (s03-the-numbered-issue-destinations-are-bank-templates-p sites))
    (consp (cadr (nth pc sites))))
  :hints (("Goal" :induct (nth pc sites)
           :in-theory (e/d (s03-the-numbered-issue-destinations-are-bank-templates-p)
                           ())))))

(local (defthmd s03-the-resolved-numbered-destination-keeps-its-template-bank
  (implies (and (natp pc) (< pc 98))
    (equal (car (acl2::tp-address (cadr (nth pc *s14-pc-insns*)) indexes))
           (caadr (nth pc *s14-pc-insns*))))
  :hints (("Goal"
           :use ((:instance s03-a-checked-instruction-table-has-a-bank-template-at-each-smaller-site
                            (sites *s14-pc-insns*)))
           :in-theory (union-theories '(acl2::tp-address car-cons cdr-cons
                                        (:e s03-the-numbered-issue-destinations-are-bank-templates-p)
                                        (:e len) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-observed-pre-head-destination-is-the-exact-decoded-sampled-reference-destination
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc age i j k ell pos limit)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled))
                  (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (equal (s260-source-issue-target (s260-core-pin "pc" observed-pre) observed-pre)
             (nth 2 (acl2::s03-sampled-decoded-transaction rom sampled)))))
  :hints (("Goal"
           :use (s03-a-progress-cursor-has-natural-cache-coordinates
                 s03-the-decoded-sampled-destination-is-the-numbered-site-destination
                 s03-the-exact-sampled-reference-transaction-stores-its-resolved-destination
                 s03-the-numbered-reference-destination-fits-its-physical-issue-address-layout
                 s03-the-physical-pre-head-issue-address-is-the-exact-flat-reference-destination
                 (:instance s03-the-released-pre-head-fetch-uses-the-actual-saved-address-coordinates-and-live-bit
                            (common (s260-source-configuration)))
                 (:instance s03-the-issue-observer-pc-is-the-physical-working-clock-pc
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance s03-the-resolved-numbered-destination-keeps-its-template-bank
                            (indexes (acl2::s03-numbered-site-index-environment i j k ell pos)))
                 (:instance s03-a-reference-destination-in-the-observer-layout-round-trips-through-the-issue-address
                            (path (s03-pre-head-issue-write-path pc))
                            (dst (acl2::tp-address (cadr (nth pc *s14-pc-insns*))
                                                  (acl2::s03-numbered-site-index-environment i j k ell pos))))
                 (:instance s03-the-issue-observer-selects-the-destination-bank-at-every-pre-head-site
                            (pre (mv-nth 0 (s03-core-effect-probe-pair
                                             (s03-source-edge-environment prior pin (s260-source-configuration))
                                             (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                                                        prior pin (s260-source-configuration))))
                                             (mv-nth 2 (s03-work-edge (s03-source-edge-environment
                                                                        prior pin (s260-source-configuration)))))))))
           :cases ((s03-pre-head-issue-write-path pc))
           :in-theory (set-difference-theories
                        (union-theories '(s03-destination-key-from-its-issue-port s03-pre-head-issue-write-path
                                          s03-reference-issue-destination-has-observer-shape-p s260-core-pin
                                          car-cons cdr-cons (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
