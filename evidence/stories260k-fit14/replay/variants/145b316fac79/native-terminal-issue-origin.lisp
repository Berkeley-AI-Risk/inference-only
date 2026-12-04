; Bind the last winner comparison to the original :winner transaction at ISSUE.
(in-package "SV")

(include-book "native-terminal-window-history" :dir :fit14-public-core
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthmd s14-final-pc102-decodes-the-four-original-winner-operands
   (equal (acl2::tp-decode (acl2::m5d-source-block 102 ell pos)
                           (acl2::m5d-pc-index 102 ell pos 511 0 0))
          (list '(:winner (:winner) (:logit acl2::i) (:best) acl2::i (:winner))
                (list (cons 'acl2::ell 0) (cons 'acl2::pos pos)
                      (cons 'acl2::i 511))))
   :hints (("Goal"
     :in-theory (enable acl2::m5d-source-block acl2::m5d-local-blocks acl2::m5d-region-blocks
                 acl2::m5d-source-region acl2::m5d-pc-index acl2::m5d-pc-dim
                 acl2::m5d-within-block acl2::m5d-body-width acl2::m5d-flat-index
                 acl2::tp-head acl2::tp-rms acl2::tp-block acl2::tp-decode)
     :do-not-induct t))))

(local
 (defthmd s14-final-pc102-cursor-transaction-reads-the-exact-winner-operands
   (let* ((ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))
          (logit (acl2::tp-read '(:logit 511) ram rom tape))
          (best (acl2::tp-read '(:best) ram rom tape))
          (old-winner (s14-m1-retained-winner ref rom)))
     (equal (acl2::m5d-cursor-transaction 102 511 0 0 ell pos ram rom tape)
            (list :winner (list (list '(:logit 511) logit) (list '(:best) best)
                                '(:immediate 511) (list '(:winner) old-winner))
                  '(:winner) (s14-final-lane-source-winner rom ref))))
   :hints (("Goal" :use s14-final-pc102-decodes-the-four-original-winner-operands
     :in-theory (union-theories '(acl2::m5d-cursor-transaction acl2::tp-transaction
          acl2::tp-args acl2::tp-address acl2::tp-indices acl2::tp-index acl2::tp-value acl2::tp-get
          s14-final-lane-source-winner s14-m1-retained-winner
          assoc-equal car-cons cdr-cons (:e assoc-equal) (:e equal) (:e consp) (:e endp) (:e nth) nth
          (:e binary-+) (:e nfix) (:e zp))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-final-pc102-view-supplies-the-exact-cursor-fields
   (implies (equal view (list 1 0 102 2 511 0 0 ell pos limit))
     (and (equal (nth 2 view) 102) (equal (nth 3 view) 2)
          (equal (nth 4 view) 511) (equal (nth 5 view) 0) (equal (nth 6 view) 0)))
   :hints (("Goal" :in-theory (enable nth) :do-not-induct t))))

(defthmd s14-final-pc102-age-two-retains-the-original-winner-issue
  (b* ((view (m5d-vg-cursor-view prior))
       (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (equal (s14-terminal-window-rank view) 0))
      (and (equal (acl2::tp-get :age ref) 2)
           (equal (acl2::tp-get :txn ref)
                  (list :winner
                        (list (list '(:logit 511) (acl2::tp-read '(:logit 511) ram rom tape))
                              (list '(:best) (acl2::tp-read '(:best) ram rom tape))
                              '(:immediate 511) (list '(:winner) (s14-m1-retained-winner ref rom)))
                        '(:winner) (s14-final-lane-source-winner rom ref))))))
  :hints (("Goal"
    :use (s14-joint-running-effect-cursor-and-transaction-are-the-original
          (:instance s14-terminal-window-rank-identifies-the-exact-cursor
             (view (m5d-vg-cursor-view prior)) (rank 0))
          (:instance s14-final-pc102-view-supplies-the-exact-cursor-fields
             (view (m5d-vg-cursor-view prior)) (ell (nth 7 (m5d-vg-cursor-view prior)))
             (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior))))
          (:instance s14-final-pc102-cursor-transaction-reads-the-exact-winner-operands
            (ell (nth 7 (m5d-vg-cursor-view prior))) (pos (nth 8 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-terminal-window-pc s14-terminal-window-age
          s14-joint-service-agrees m5ds-cursor-cache-and-tape m5ds-cache-engine-invariant
          m5d-active-state-p m5d-canonical-running acl2::m5d-engine-valid
          nth (:e nth) (:e <) (:e zp) (:e nfix) (:e natp) (:e binary-+) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-final-pc102-emits-the-original-winner-issue-on-this-edge
  (b* ((pins (list 1 rx))
       (txn (acl2::tp-get :txn ref)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (equal (s14-terminal-window-rank (m5d-vg-cursor-view prior)) 0))
      (and (equal (mv-nth 1 (acl2::tp-cycle pins edge rom ref))
                  (list (list :issue (acl2::tp-get :owner ref) :winner (cadr txn) '(:winner))))
           (equal (mv-nth 2 (acl2::tp-cycle pins edge rom ref)) nil))))
  :hints (("Goal"
    :use ((:instance s14-final-pc102-age-two-retains-the-original-winner-issue
            (pins (list 1 rx)))
          (:instance s14-original-running-reference-observes-only-its-phase-and-cannot-prematurely-commit
            (s ref) (pins (list 1 rx)))
          (:instance s14-original-run-has-no-accepted-clear (pins (list 1 rx)))
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins (list 1 rx)) (acl2::s ref)))
    :in-theory (union-theories '(s14-m1-instruction-effects s14-m1-active-completion-p
          s14-m1-slot-final-p s14-m1-effective-txn acl2::tp-slot acl2::m5ds-phase
          member-equal (:e member-equal) (:e nfix) (:e zp) (:e binary-+) (:e equal)
          nth (:e nth) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

; The four values are read from the separate fitted PC102 operand contacts.
; Comparison is with the actual retained argument list, in ISSUE order.
(defund s14-winner-issue-contacts-match-the-retained-arguments-p (pins prior ref)
  (let ((words (s14-winner-native-issue-words prior (car pins) (cadr pins)))
        (args (cadr (acl2::tp-get :txn ref))))
    (and (integer-listp words)
         (equal (logext 40 (nth 0 words)) (cadar args))
         (equal (logext 48 (nth 1 words)) (cadadr args))
         (equal (nth 2 words) (cadr (nth 2 args)))
         (unsigned-byte-p 9 (nth 3 words))
         (equal (nth 3 words) (cadr (nth 3 args))))))

(defthmd s14-final-pc102-retained-issue-and-fitted-pins-supply-the-winner-window
  (implies (and (s14-joint-service-agrees rom prior phase ref)
                (equal (acl2::m5ds-phase pins ref) :run)
                (equal (s14-terminal-window-rank (m5d-vg-cursor-view prior)) 0)
                (s14-winner-issue-contacts-match-the-retained-arguments-p pins prior ref))
    (s14-final-winner-issue-operands-match prior pins rom ref))
  :hints (("Goal" :use s14-final-pc102-age-two-retains-the-original-winner-issue
    :in-theory (union-theories '(s14-winner-issue-contacts-match-the-retained-arguments-p
          s14-final-winner-issue-operands-match car-cons cdr-cons nth (:e nth)
          (:e binary-+) (:e zp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-final-pc102-fitted-signed-comparison-is-the-original-greedy-word
  (let ((words (s14-winner-native-issue-words prior (car pins) (cadr pins))))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (equal (s14-terminal-window-rank (m5d-vg-cursor-view prior)) 0)
                  (s14-winner-issue-contacts-match-the-retained-arguments-p pins prior ref))
      (and (unsigned-byte-p 9 (nth 3 (acl2::tp-get :txn ref)))
           (equal (s14-winner-signed-argmax words) (nth 3 (acl2::tp-get :txn ref))))))
  :hints (("Goal"
    :use (s14-final-pc102-age-two-retains-the-original-winner-issue
          s14-final-pc102-retained-issue-and-fitted-pins-supply-the-winner-window)
    :in-theory (union-theories '(s14-final-winner-issue-operands-match s14-winner-signed-argmax
          s14-final-lane-source-winner (:e unsigned-byte-p)
          nth (:e nth) (:e binary-+) (:e zp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
