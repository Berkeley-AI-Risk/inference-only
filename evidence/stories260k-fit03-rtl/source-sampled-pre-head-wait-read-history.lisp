(in-package "SV")
(include-book "source-sampled-pre-head-wait-read-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-wait-core-effect"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-reference-lookup-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-core-indexed-read-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-reference-opcodes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-first-fetch-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-an-indexed-wait-cursor-selects-neither-divider-nor-square-root
  (implies (and (member-equal pc '(1 48 76))
                (s14-progress-domain (list 1 0 pc 1 i j k ell pos limit)))
    (not (member-equal (car (s14-progress-decode pc pos)) '(9 11))))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc 1 i j k ell pos limit)))
                 s03-the-fit03-pre-head-decoder-encodes-the-reference-template-operation)
           :in-theory (union-theories '(true-listp len nth member-equal car-cons cdr-cons (:e zp)
                                        (:e binary-+) (:e equal) (:e natp) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-observed-wait-cursor-is-past-the-instruction-first-fetch
  (implies (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                  (list 1 0 pc 1 i j k ell pos limit))
    (equal (s260-core-pin "age" pre) 1))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-core-pin s260-pin
                                        cons-equal car-cons cdr-cons (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthm s03-a-measured-indexed-row-with-the-reference-event-has-its-reference-key-and-word
  (implies (and (member-equal bank '(:weights :exp))
                (equal rows (list (list bank (cadar rows) (caddar rows))))
                (equal (s260-effect-rows :read owner rows) (list (list :read owner key value))))
    (equal rows (list (list bank key value))))
  :hints (("Goal"
           :in-theory (union-theories '(s260-effect-rows member-equal endp cons-equal
                                        car-cons cdr-cons (:e equal) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil))

(local (defthmd s03-appending-no-wait-rows-keeps-the-direct-read-alist
  (implies (alistp reads) (equal (append reads nil) reads))
  :hints (("Goal" :induct (len reads) :in-theory (enable alistp binary-append)))))

(local (defthmd s03-the-indexed-site-observer-roles-are-the-direct-prefix-followed-by-its-bank
  (implies (member-equal pc '(1 48 76))
    (equal (cadr (nth pc *s260-mux-roles*))
           (append (s03-reference-template-read-roles (cddr (nth pc *s14-pc-insns*)))
                   (list (if (equal pc 1) :weights :exp)))))
  :hints (("Goal"
           :in-theory (union-theories '(member-equal car-cons cdr-cons (:e equal) (:e car) (:e cdr)
                                        (:e nth) (:e s03-reference-template-read-roles) (:e binary-append))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((env '(s03-source-edge-environment prior pin (s260-source-configuration)))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (post `(mv-nth 2 (s03-work-edge ,env)))
       (observed-pre `(mv-nth 0 (s03-core-effect-probe-pair ,env ,pre ,post)))
       (observed-post `(mv-nth 1 (s03-core-effect-probe-pair ,env ,pre ,post)))
       (rom-rows `(s260-rom-rows ,observed-pre ,observed-post))
       (cursor '(list 1 0 pc 1 i j k ell pos limit))
       (rom '(acl2::stories260k-fixed-rom))
       (configured '(mv-nth 1 (s03-configured-source-edge prior pin (s260-source-configuration))))
       (tx `(acl2::s03-sampled-decoded-transaction ,rom sampled))
       (key `(caar (last (cadr ,tx))))
       (value `(cadar (last (cadr ,tx))))
       (owner '(acl2::tp-get :owner sampled))
       (bank '(if (equal pc 1) :weights :exp))
       (indexed '(member-equal pc '(1 48 76)))
       (clock '(s03-observed-core-edge prior pin (acl2::tp-get :owner sampled) (cadr ghost)))
       (rows `(mv-nth 2 ,clock))
       (core-ok `(equal (mv-nth 1 ,clock) (mv-nth 1 (acl2::ts-core-clock ,rom sampled)))))
    `(progn
       (local (defthmd s03-an-indexed-wait-with-the-reference-effect-saves-the-reference-lookup-row
         (implies (and ,indexed
                       (s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
                       (s14-progress-domain ,cursor) (equal (s03-pre-head-saved-cursor prior) ,cursor)
                       (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" ,pre) 0)
                       (consp (acl2::tp-get :plan sampled))
                       (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                       (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
                       ,core-ok)
           (equal ,rows (list (list ,bank ,key ,value))))
         :hints (("Goal"
                  :use (s03-an-indexed-wait-cursor-selects-neither-divider-nor-square-root
                        (:instance s03-the-released-noniterative-wait-clock-emits-only-the-indexed-rom-read
                                   (owner ,owner) (earlier-reads (cadr ghost)))
                        (:instance s03-the-released-pre-head-wait-observer-selects-at-most-one-rom-read
                                   (common (s260-source-configuration)))
                        (:instance s03-the-released-wait-observer-saves-only-the-physically-selected-indexed-rom-row
                                   (owner ,owner) (earlier-reads (cadr ghost)))
                        (:instance s03-the-aligned-indexed-wait-reference-argument-list-ends-in-its-one-reported-rom-read
                                   (rom ,rom))
                        (:instance s03-a-measured-indexed-row-with-the-reference-event-has-its-reference-key-and-word
                                   (bank ,bank) (owner ,owner) (key ,key) (value ,value) (rows ,rom-rows)))
                  :in-theory (union-theories '(member-equal mv-nth car-cons cdr-cons
                                               (:e equal) (:e zp) (:e binary-+))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-a-wait-clock-appends-its-measured-rows-under-the-current-owner
         (implies (and (equal (s03-pre-head-saved-cursor prior) ,cursor)
                       (equal (car ghost) ,owner)
                       (equal (s260-pin "rst_n" ,pre) 1) (equal (s260-pin "clear" ,pre) 0)
                       (equal (s260-pin "core_busy" ,pre) 1) (equal (s260-pin "done" ,pre) 0))
           (equal (mv-nth 2 (s03-observe-sampled-source-edge prior pin edge ghost))
                  (list ,owner (append (cadr ghost) ,rows))))
         :hints (("Goal"
                  :use ((:instance s03-the-active-service-observer-keeps-the-owner-and-saves-the-measured-read-list
                                   (pins pin))
                        (:instance s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                                   (common (s260-source-configuration)) (pins pin))
                        (:instance s03-the-observed-wait-cursor-is-past-the-instruction-first-fetch (pre ,pre)))
                  :in-theory (union-theories '((:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd s03-the-indexed-wait-clock-saves-the-complete-ordered-reference-operands-for-issue
         (let* ((direct-roles (s03-reference-template-read-roles (cddr (nth pc *s14-pc-insns*))))
                (direct-args (s03-sampled-direct-fetch-arguments ,tx))
                (ghost-next (mv-nth 2 (s03-observe-sampled-source-edge prior pin edge ghost))))
           (implies (and ,indexed
                         (s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
                         (s14-progress-domain ,cursor) (equal (s03-pre-head-saved-cursor prior) ,cursor)
                         (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" ,pre) 0)
                         (consp (acl2::tp-get :plan sampled)) (equal (car ghost) ,owner)
                         (equal (car (s03-service-sampler-state prior)) 0)
                         (s03-physical-packet-header-state-p ,configured partial wait length 1 0 0 winner)
                         (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                         (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
                         ,core-ok
                         (alistp (cadr ghost)) (not (assoc-eq ,bank (cadr ghost)))
                         (s03-operand-roles-read-their-numbered-reference-arguments-p
                           direct-roles direct-args (cadr ghost)))
             (and (equal (car ghost-next) ,owner)
                  (s03-operand-roles-read-their-numbered-reference-arguments-p
                    (cadr (nth pc *s260-mux-roles*)) (cadr ,tx) (cadr ghost-next)))))
         :hints (("Goal"
                  :use (s03-an-indexed-wait-with-the-reference-effect-saves-the-reference-lookup-row
                        s03-a-wait-clock-appends-its-measured-rows-under-the-current-owner
                        s03-a-working-packet-header-gives-the-owner-logic-its-busy-and-done-inputs
                        (:instance s03-the-released-working-core-before-score-retirement-has-only-core-work-ports-enabled
                                   (age 1) (pins pin))
                        (:instance s03-the-aligned-indexed-wait-reference-argument-list-ends-in-its-one-reported-rom-read
                                   (rom ,rom))
                        s03-the-indexed-site-observer-roles-are-the-direct-prefix-followed-by-its-bank
                        (:instance s03-an-indexed-wait-read-completes-the-ordered-operands-after-the-direct-fetch
                                   (roles (s03-reference-template-read-roles (cddr (nth pc *s14-pc-insns*))))
                                   (args (s03-sampled-direct-fetch-arguments ,tx))
                                   (reads (cadr ghost)) (bank ,bank) (key ,key) (value ,value)))
                  :in-theory (union-theories '(s03-released-clock-has-only-core-work-p member-equal
                                               car-cons cdr-cons (:e equal) (:e natp) (:e <))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t)))
       (defthmd s03-an-ordinary-wait-clock-keeps-the-owner-and-direct-fetch-history
         (implies (and (not ,indexed)
                       (s14-progress-domain ,cursor) (equal (s03-pre-head-saved-cursor prior) ,cursor)
                       (natp pc) (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" ,pre) 0)
                       (equal (car (s03-service-sampler-state prior)) 0)
                       (s03-physical-packet-header-state-p ,configured partial wait length 1 0 0 winner)
                       (equal (car ghost) ,owner) (alistp (cadr ghost)))
           (equal (mv-nth 2 (s03-observe-sampled-source-edge prior pin edge ghost))
                  (list ,owner (cadr ghost))))
         :hints (("Goal"
                  :use (s03-a-wait-clock-appends-its-measured-rows-under-the-current-owner
                        s03-a-working-packet-header-gives-the-owner-logic-its-busy-and-done-inputs
                        (:instance s03-the-released-working-core-before-score-retirement-has-only-core-work-ports-enabled
                                   (age 1) (pins pin))
                        (:instance s03-the-released-wait-observer-saves-only-the-physically-selected-indexed-rom-row
                                   (owner ,owner) (earlier-reads (cadr ghost))))
                  :in-theory (union-theories '(s03-released-clock-has-only-core-work-p
                                               s03-appending-no-wait-rows-keeps-the-direct-read-alist
                                               (:e <) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
