(in-package "SV")
(include-book "native-effect-m1-retirement" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)
(include-book "kv-clock-source" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

; The final head block has two instructions per logit. PC102 publishes the
; winner for a lane before PC103 updates the distinct best-value register.
(local
 (defund s14-terminal-head-block (pos)
   (acl2::tp-block '(512)
     '((:winner (:winner) (:logit acl2::i) (:best) acl2::i (:winner))
       (:max (:best) (:best) (:logit acl2::i)))
     0 pos)))

(local
 (defthmd s14-terminal-source-blocks
   (and (equal (acl2::m5d-remaining-plan 103 ell pos limit)
               (list (s14-terminal-head-block pos)))
        (equal (acl2::m5d-source-block 102 ell pos) (s14-terminal-head-block pos))
        (equal (acl2::m5d-source-block 103 ell pos) (s14-terminal-head-block pos)))
   :hints (("Goal" :in-theory
     (enable s14-terminal-head-block acl2::m5d-remaining-plan acl2::m5d-after-region
       acl2::m5d-source-block acl2::m5d-local-blocks acl2::m5d-region-blocks
       acl2::m5d-source-region acl2::tp-head acl2::tp-block acl2::tp-rms)
     :do-not-induct t))))

(defthm s14-terminal-source-live-indices
  (implies (acl2::m5d-live-coordinate-p 103 age 511 j k ell pos limit)
    (and (equal j 0) (equal k 0)))
  :rule-classes nil
  :hints (("Goal" :use s14-terminal-source-blocks
    :in-theory (e/d (acl2::m5d-live-coordinate-p acl2::m5d-pc-dim
                     s14-terminal-head-block acl2::tp-block)
                   (acl2::m5d-hardware-coordinate-p acl2::m5d-pc-slot acl2::m5d-source-block))
    :do-not-induct t)))

(local
 (defthmd s14-terminal-source-count
   (equal (acl2::tp-count (s14-terminal-head-block pos)) 1024)
   :hints (("Goal" :in-theory (enable s14-terminal-head-block acl2::tp-block
                                       acl2::tp-count acl2::tp-product)))))

(defthmd s14-pc103-final-lane-decodes-the-original-max-store
  (let ((txn (acl2::m5d-cursor-transaction 103 511 0 0 ell pos ram rom tape)))
    (and (equal (car txn) :max)
         (equal (nth 2 txn) '(:best))))
  :hints (("Goal" :use s14-terminal-source-blocks
    :in-theory (e/d (acl2::m5d-cursor-transaction acl2::m5d-pc-index
      acl2::m5d-pc-dim acl2::m5d-within-block acl2::m5d-body-width
      acl2::m5d-flat-index s14-terminal-head-block acl2::tp-block acl2::tp-decode
      acl2::tp-transaction acl2::tp-address acl2::tp-indices)
      (acl2::m5d-source-block acl2::tp-read acl2::tp-value acl2::tp-args))
    :do-not-induct t)))


(local
 (defthmd s14-final-lane-source-cursor-index
   (implies (or (equal pc 102) (equal pc 103))
     (equal (acl2::m5d-logical-cursor (list 1 0 pc age 511 0 0 ell pos limit))
            (list (list (s14-terminal-head-block pos))
                  (if (equal pc 102) 1022 1023) age)))
   :hints (("Goal" :cases ((equal pc 102))
     :in-theory (enable acl2::m5d-logical-cursor acl2::m5d-flat-index
       s14-terminal-head-block acl2::m5d-remaining-plan acl2::m5d-after-region
       acl2::m5d-source-block acl2::m5d-local-blocks acl2::m5d-region-blocks
       acl2::m5d-source-region acl2::tp-head acl2::tp-block acl2::tp-rms)
     :do-not-induct t))))

(local
 (defthm s14-terminal-source-pair-equality
   (equal (equal (cons a b) (cons c d))
          (and (equal a c) (equal b d)))))

(defthmd s14-aligned-final-source-cursor-is-the-terminal-max-entry
  (implies
    (and (acl2::m5d-live-coordinate-p 103 7 511 j k ell pos limit)
         (equal (acl2::m5d-reference-cursor ref)
                (acl2::m5d-logical-cursor (list 1 0 103 7 511 j k ell pos limit)))
         (equal (acl2::tp-get :txn ref)
                (acl2::m5d-cursor-transaction 103 511 j k ell pos
                  (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref))))
    (s14-m1-terminal-max-entry ref))
  :hints (("Goal"
    :use ((:instance s14-terminal-source-live-indices (age 7))
          (:instance s14-final-lane-source-cursor-index (pc 103) (age 7))
          s14-terminal-source-count
          (:instance s14-pc103-final-lane-decodes-the-original-max-store
            (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))))
    :in-theory (union-theories '(s14-m1-terminal-max-entry acl2::m5d-reference-cursor
      s14-terminal-source-pair-equality car-cons cdr-cons (:e nfix) (:e binary-+)) (theory 'minimal-theory))
    :do-not-induct t)))

(local
 (defthmd s14-decode-final-head-winner
   (equal (acl2::tp-decode (s14-terminal-head-block pos) 1022)
          (list '(:winner (:winner) (:logit acl2::i) (:best) acl2::i (:winner))
                (list (cons 'acl2::ell 0) (cons 'acl2::pos pos)
                      (cons 'acl2::i 511))))
   :hints (("Goal" :in-theory
     (enable s14-terminal-head-block acl2::tp-block acl2::tp-decode)
     :do-not-induct t))))

(local
 (defthmd s14-decoded-final-head-max-transaction
   (let ((logit (acl2::tp-read '(:logit 511) ram rom tape))
         (best (acl2::tp-read '(:best) ram rom tape)))
     (equal (acl2::tp-transaction (acl2::tp-decode (s14-terminal-head-block pos) 1023)
                                  ram rom tape)
            (list :max (list (list '(:best) best) (list '(:logit 511) logit))
                  '(:best) (max best logit))))
   :hints (("Goal" :in-theory (e/d (s14-terminal-head-block
      acl2::tp-block acl2::tp-decode acl2::tp-transaction acl2::tp-args
      acl2::tp-address acl2::tp-indices acl2::tp-index acl2::tp-value)
      (acl2::tp-read))
     :do-not-induct t))))

(defun s14-final-lane-source-winner (rom ref)
  (let ((ram (acl2::tp-get :ram ref))
        (tape (acl2::tp-get :tape ref)))
    (if (< (acl2::tp-read '(:best) ram rom tape)
           (acl2::tp-read '(:logit 511) ram rom tape))
        511
      (s14-m1-retained-winner ref rom))))

(local
 (defthmd s14-final-head-pc102-writes-the-last-argmax
   (let ((block (s14-terminal-head-block pos))
         (ram (acl2::tp-get :ram ref))
         (tape (acl2::tp-get :tape ref))
         (logit (acl2::tp-read '(:logit 511) (acl2::tp-get :ram ref)
                              rom (acl2::tp-get :tape ref)))
         (best (acl2::tp-read '(:best) (acl2::tp-get :ram ref)
                             rom (acl2::tp-get :tape ref))))
     (equal (acl2::tp-transaction (acl2::tp-decode block 1022) ram rom tape)
            (list :winner (list (list '(:logit 511) logit)
                                (list '(:best) best) (list :immediate 511)
                                (list '(:winner) (s14-m1-retained-winner ref rom)))
                  '(:winner) (s14-final-lane-source-winner rom ref))))
   :hints (("Goal" :use (s14-decode-final-head-winner)
     :in-theory (union-theories
       '(s14-final-lane-source-winner s14-m1-retained-winner
         acl2::tp-transaction acl2::tp-args acl2::tp-address acl2::tp-indices
         acl2::tp-index acl2::tp-value acl2::tp-get assoc-equal
         car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e nth) (:e nfix)
         (:e integerp) (:e equal) (:e endp) (:e nthcdr) nth
         (:e binary-+) (:e zp))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-terminal-source-bank-update
   (equal (acl2::tp-get a (put-assoc-equal b v ram))
          (if (equal a b) v (acl2::tp-get a ram)))
   :hints (("Goal" :use ((:instance s14-m1-state-field-of-update (s ram)))
     :in-theory (union-theories '(acl2::tp-set) (theory 'minimal-theory))))))

(local
 (defthmd s14-final-head-scalar-store-reads
   (and (equal (acl2::tp-read '(:winner) (acl2::tp-write '(:best) b ram) rom tape)
               (acl2::tp-read '(:winner) ram rom tape))
        (equal (acl2::tp-read '(:winner) (acl2::tp-write '(:winner) w ram) rom tape)
               (ifix w)))
   :hints (("Goal" :in-theory (union-theories
     '(acl2::tp-read acl2::tp-write s14-terminal-source-bank-update
       (:e butlast) (:e last) (:e car) (:e cdr) (:e equal))
     (theory 'minimal-theory))))))

(local
 (defthmd s14-final-head-candidate-is-an-integer
    (integerp (s14-final-lane-source-winner rom ref))
   :hints (("Goal" :in-theory (enable s14-final-lane-source-winner s14-m1-retained-winner)))
   :rule-classes :type-prescription))

(local
 (defthmd s14-run-final-head-block-recovers-the-source-winner
   (implies (or (equal left 1) (equal left 2))
     (equal (acl2::tp-read '(:winner)
              (acl2::tp-run-block left (s14-terminal-head-block pos)
                (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref))
              rom (acl2::tp-get :tape ref))
            (if (equal left 1) (s14-m1-retained-winner ref rom)
              (s14-final-lane-source-winner rom ref))))
   :hints (("Goal" :cases ((equal left 1))
     :use (s14-terminal-source-count)
     :expand ((:free (b ram tape) (acl2::tp-run-block 2 b ram rom tape))
              (:free (b ram tape) (acl2::tp-run-block 1 b ram rom tape))
              (:free (b ram tape) (acl2::tp-run-block 0 b ram rom tape)))
     :in-theory (e/d (s14-decoded-final-head-max-transaction
          s14-final-head-pc102-writes-the-last-argmax s14-final-head-scalar-store-reads
          s14-final-head-candidate-is-an-integer s14-m1-retained-winner)
          (acl2::tp-run-block acl2::tp-count acl2::tp-decode acl2::tp-transaction
           acl2::tp-read acl2::tp-write acl2::tp-get))
     :do-not-induct t))))

(defthmd s14-final-lane-source-cursor-determines-the-final-ram-winner
  (implies (and (or (equal pc 102) (equal pc 103))
            (equal (acl2::m5d-reference-cursor ref)
                   (acl2::m5d-logical-cursor (list 1 0 pc age 511 0 0 ell pos limit))))
    (equal (acl2::tp-read '(:winner) (acl2::m5d-final-ram rom ref)
                         rom (acl2::tp-get :tape ref))
           (if (equal pc 102) (s14-final-lane-source-winner rom ref)
             (s14-m1-retained-winner ref rom))))
  :hints (("Goal" :use (s14-final-lane-source-cursor-index s14-terminal-source-count
           (:instance s14-run-final-head-block-recovers-the-source-winner
             (left (if (equal pc 102) 2 1))))
    :in-theory (e/d (acl2::m5d-final-ram acl2::m5d-reference-cursor)
          (acl2::m5d-logical-cursor acl2::tp-get acl2::tp-count
           acl2::tp-read acl2::tp-run-block))
    :do-not-induct t)))
