(in-package "SV")
(include-book "source-sampled-pre-head-released-fetch-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-core-read-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-core-only-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-packet-from-receiver"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-first-fetch-clock-measures-saved-age-zero
  (implies (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                  (list 1 0 pc 0 i j k ell pos limit))
    (equal (s260-core-pin "age" pre) 0))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-core-pin s260-pin
                                        cons-equal car-cons cdr-cons (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-working-packet-header-measures-core-busy-and-no-completion
  (implies (s03-physical-packet-header-state-p pre partial wait length 1 0 0 winner)
    (equal (s03-measured-paths '("core_busy" "done") pre) '(1 0)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-physical-packet-header-state-p s03-measured-paths
                                        cons-equal car-cons cdr-cons (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-working-packet-header-gives-the-owner-logic-its-busy-and-done-inputs
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre &) (s03-work-edge env))
       ((mv & configured &) (s03-configured-source-edge prior pin (s260-source-configuration))))
    (implies (s03-physical-packet-header-state-p configured partial wait length 1 0 0 winner)
      (and (equal (s260-pin "core_busy" pre) 1) (equal (s260-pin "done" pre) 0))))
  :hints (("Goal"
           :use ((:instance s03-a-working-packet-header-measures-core-busy-and-no-completion
                            (pre (mv-nth 1 (s03-configured-source-edge prior pin (s260-source-configuration)))))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("core_busy" "done"))
                            (env (s03-source-edge-environment prior pin (s260-source-configuration)))))
           :in-theory (union-theories '(s03-configured-source-edge s03-measured-paths s260-pin
                                        cons-equal car-cons cdr-cons
                                        (:e s03-known-measured-paths-p) (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-sampled-core-read-list-is-the-measured-and-reordered-read-rows
  (equal (mv-nth 1 (s03-core-effect-observation pre post owner earlier-reads))
         (s260-reorder-source-reads
             (and (natp (s260-core-pin "pc" pre)) (cadr (nth (s260-core-pin "pc" pre) *s260-mux-roles*)))
             (s260-source-access-rows nil pre post)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-core-effect-observation mv-nth car-cons cdr-cons
                                        (:e binary-+) (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-first-fetch-clock-replaces-the-observers-saved-read-list
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre &) (s03-work-edge env))
       ((mv & configured &) (s03-configured-source-edge prior pin (s260-source-configuration)))
       ((mv & & reads &) (s03-observed-core-edge prior pin (car ghost) (cadr ghost))))
    (implies (and (equal (s03-pre-head-saved-cursor prior) (list 1 0 pc 0 i j k ell pos limit))
                  (natp pc) (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (equal (car (s03-service-sampler-state prior)) 0)
                  (s03-physical-packet-header-state-p configured partial wait length 1 0 0 winner))
      (equal (mv-nth 2 (s03-observe-sampled-source-edge prior pin edge ghost))
             (list (car ghost) reads))))
  :hints (("Goal"
           :use ((:instance s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                            (common (s260-source-configuration)) (pins pin))
                 (:instance s03-the-first-fetch-clock-measures-saved-age-zero
                            (pre (mv-nth 1 (s03-work-edge
                                             (s03-source-edge-environment prior pin (s260-source-configuration))))))
                 (:instance s03-the-released-working-core-before-score-retirement-has-only-core-work-ports-enabled
                            (age 0) (pins pin))
                 s03-a-working-packet-header-gives-the-owner-logic-its-busy-and-done-inputs
                 (:instance s03-the-active-service-observer-keeps-the-owner-and-saves-the-measured-read-list (pins pin)))
           :in-theory (union-theories '(s03-released-clock-has-only-core-work-p binary-append (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-direct-fetch-at-an-indexed-site-has-no-early-read-of-the-indexed-bank
  (let ((bank (if (equal pc 1) :weights :exp)))
    (implies (and (member-equal pc '(1 48 76))
                  (equal (strip-cars rows) (s03-direct-fetch-bank-inventory pc)))
      (not (assoc-eq bank rows))))
  :hints (("Goal"
           :use ((:instance s260-lookup-missing-if-the-read-bank-is-absent
                            (bank (if (equal pc 1) :weights :exp))))
           :in-theory (union-theories '(member-equal (:e equal) (:e s03-direct-fetch-bank-inventory))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-removing-a-read-row-keeps-the-fetch-alist
  (implies (alistp rows) (alistp (remove1-equal row rows)))
  :hints (("Goal" :induct (remove1-equal row rows)
           :in-theory (enable alistp remove1-equal)))))

(local (defthmd s03-an-alist-fetch-match-is-a-defined-read-row
  (implies (and (alistp rows) (assoc-equal key rows))
    (consp (assoc-equal key rows)))
  :hints (("Goal" :induct (assoc-equal key rows)
           :in-theory (enable assoc-equal alistp)))))

(local (defthmd s03-ordering-the-fetch-rows-keeps-their-alist-type
  (implies (alistp rows) (alistp (s260-reorder-source-reads roles rows)))
  :hints (("Goal" :induct (s260-reorder-source-reads roles rows)
           :in-theory (union-theories '(s260-reorder-source-reads alistp
                                        s03-removing-a-read-row-keeps-the-fetch-alist
                                        s03-an-alist-fetch-match-is-a-defined-read-row
                                        endp car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(generalize eliminate-destructors)))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (env '(s03-source-edge-environment prior pin (s260-source-configuration)))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (post `(mv-nth 2 (s03-work-edge ,env)))
       (observed-pre `(mv-nth 0 (s03-core-effect-probe-pair ,env ,pre ,post)))
       (observed-post `(mv-nth 1 (s03-core-effect-probe-pair ,env ,pre ,post)))
       (reads `(s260-source-access-rows nil ,observed-pre ,observed-post))
       (roles '(s03-reference-template-read-roles (cddr (nth pc *s14-pc-insns*))))
       (args `(s03-sampled-direct-fetch-arguments (acl2::s03-sampled-decoded-transaction ,rom sampled)))
       (direct-state '(s03-released-direct-fetch-state-p prior pin sampled greedy tail shadow dirty marks pc i j k ell pos limit))
       (witness `(s03-each-numbered-fetch-role-reports-its-argument-p-witness ,roles ,args ,reads))
       (order `(and (natp (s260-core-pin "pc" ,observed-pre))
                    (cadr (nth (s260-core-pin "pc" ,observed-pre) *s260-mux-roles*))))
       (new-reads '(mv-nth 2 (s03-observed-core-edge prior pin (car ghost) (cadr ghost))))
       (indexed-bank '(if (equal pc 1) :weights :exp)))
    `(progn
       (local (defthmd s03-the-observed-raw-fetch-rows-match-the-complete-direct-argument-list
         (implies ,direct-state
           (s03-operand-roles-read-their-numbered-reference-arguments-p ,roles ,args ,reads))
         :hints (("Goal"
                  :use ((:instance s03-the-direct-role-list-has-one-entry-for-each-declared-operand
                                   (operands (cddr (nth pc *s14-pc-insns*))))
                        (:instance s03-the-measured-first-fetch-reports-the-numbered-sampled-operand (arg ,witness))
                        (:instance s03-a-matching-full-fetch-slot-is-a-matching-direct-fetch-slot
                                   (rom ,rom) (arg ,witness) (rows ,reads))
                        (:instance s03-the-aligned-reference-fetch-list-and-direct-roles-have-the-same-length (rom ,rom))
                        (:instance s03-numbered-fetch-role-agreement-establishes-agreement-for-the-complete-argument-list
                                   (roles ,roles) (args ,args) (rows ,reads)))
                  :expand ((s03-each-numbered-fetch-role-reports-its-argument-p ,roles ,args ,reads))
                  :in-theory (union-theories '(s03-released-direct-fetch-state-p) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-observer-records-the-complete-direct-operands-and-reserves-the-indexed-bank
         (implies ,direct-state
           (and (alistp ,new-reads)
                (s03-operand-roles-read-their-numbered-reference-arguments-p ,roles ,args ,new-reads)
                (implies (member-equal pc '(1 48 76)) (not (assoc-eq ,indexed-bank ,new-reads)))))
         :hints (("Goal"
                  :use (s03-the-observed-raw-fetch-rows-match-the-complete-direct-argument-list
                        (:instance s03-the-complete-physical-reads-form-an-alist-for-every-observation
                                   (pre ,observed-pre) (post ,observed-post))
                        (:instance s03-ordering-the-fetch-rows-keeps-their-alist-type
                                   (roles ,order) (rows ,reads))
                        (:instance s03-ordering-the-measured-reads-preserves-the-numbered-argument-agreement
                                   (roles ,roles) (args ,args) (order ,order) (rows ,reads))
                        (:instance s03-ordering-the-measured-reads-preserves-the-first-row-at-every-bank
                                   (key ,indexed-bank) (roles ,order) (rows ,reads))
                        (:instance s03-the-sampled-core-read-list-is-the-measured-and-reordered-read-rows
                                   (pre ,observed-pre) (post ,observed-post)
                                   (owner (car ghost)) (earlier-reads (cadr ghost)))
                        (:instance s03-an-age-zero-observation-lists-exactly-the-distinct-required-direct-fetch-banks
                                   (rom ,rom))
                        (:instance s03-a-direct-fetch-at-an-indexed-site-has-no-early-read-of-the-indexed-bank (rows ,reads)))
                  :expand ((s03-observed-core-edge prior pin (car ghost) (cadr ghost)))
                  :in-theory (union-theories '(s03-released-direct-fetch-state-p mv-nth
                                               car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-released-first-fetch-saves-its-direct-operand-provenance-for-issue
         (let ((configured (mv-nth 1 (s03-configured-source-edge prior pin (s260-source-configuration))))
               (ghost-next (mv-nth 2 (s03-observe-sampled-source-edge prior pin edge ghost))))
           (implies (and ,direct-state
                         (s03-physical-packet-header-state-p configured partial wait length 1 0 0 winner)
                         (equal (car ghost) (acl2::tp-get :owner sampled)))
             (and (equal (car ghost-next) (acl2::tp-get :owner sampled))
                  (alistp (cadr ghost-next))
                  (s03-operand-roles-read-their-numbered-reference-arguments-p ,roles ,args (cadr ghost-next))
                  (implies (member-equal pc '(1 48 76)) (not (assoc-eq ,indexed-bank (cadr ghost-next)))))))
         :hints (("Goal"
                  :use (s03-the-first-fetch-clock-replaces-the-observers-saved-read-list
                        s03-the-observer-records-the-complete-direct-operands-and-reserves-the-indexed-bank)
                  :in-theory (union-theories '(s03-released-direct-fetch-state-p car-cons cdr-cons)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
