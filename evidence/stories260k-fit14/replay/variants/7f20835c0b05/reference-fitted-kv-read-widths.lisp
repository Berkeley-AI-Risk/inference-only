; The original K/V read operands have their full fitted signed width at
; every score and weighted-value MAC prefix.
(in-package "ACL2")

(include-book "reference-fitted-region-prefix" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)
(include-book "fitted-attention-score-site-layout" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)
(include-book "reached-attention" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable tp-count tp-read tp-write tp-decode tp-transaction
                            tp-run-plan tp-run-block s14-reference-span
                            s14-reference-span-is-the-m1-block-suffix (tau-system))))

(local
 (defthmd m5d-weighted-value-mac-uses-the-original-attention-block
   (let ((attend (tp-attend ell pos)))
     (and (equal (m5d-source-block 51 ell pos) (nth 7 attend))
          (equal (take (car (m5d-layout 51)) (m5d-region-blocks 51 ell pos))
                 (append (take 15 (tp-layer ell pos)) (take 7 attend)))))
   :hints (("Goal"
     :in-theory (enable m5d-layout m5d-source-block m5d-local-blocks m5d-region-blocks
                       m5d-source-region tp-layer tp-rms tp-project tp-rope tp-attend tp-block
                       nth nthcdr take)
     :do-not-induct t))))

(local
 (defthmd m5d-read-mac-blocks-and-their-post-ingest-prefix-do-not-write-cache
   (let* ((attend (tp-attend ell pos))
          (cut (if (equal pc 43) 3 7))
          (post-ingest (take (1- cut) (cdr attend))))
     (implies (and (member-equal pc '(43 51)) (s14-cache-bank-p bank))
       (and (equal (take cut attend) (cons (car attend) post-ingest))
            (s14-plan-does-not-write-bank post-ingest bank)
            (s14-body-does-not-write-bank (cadr (nth cut attend)) bank))))
   :hints (("Goal"
     :cases ((equal pc 43) (eq bank :kc))
     :in-theory (enable tp-attend tp-block s14-cache-bank-p
         s14-body-does-not-write-bank s14-plan-does-not-write-bank take nth)
     :do-not-induct t))))

(local
 (defthmd m5d-nth-in-cache-read-body-has-a-separate-destination
   (implies (and (s14-cache-bank-p bank) (s14-body-does-not-write-bank body bank))
     (not (equal (caadr (nth index body)) bank)))
   :hints (("Goal"
     :induct (nth index body)
     :in-theory (enable s14-body-does-not-write-bank s14-cache-bank-p nth)))))

(local
 (defthmd m5d-step-in-cache-read-operand-prefix-preserves-the-selected-word
   (let ((tx (tp-transaction (tp-decode block i) ram rom tape))
         (key (list bank layer time lane)))
     (implies (and (s14-cache-bank-p bank) (s14-body-does-not-write-bank (cadr block) bank))
       (equal (tp-read key (tp-write (nth 2 tx) (nth 3 tx) ram) rom tape)
              (tp-read key ram rom tape))))
   :hints (("Goal"
     :use (s14-m1-decode-and-transaction-preserve-destination-bank
           (:instance m5d-nth-in-cache-read-body-has-a-separate-destination
             (index (mod (nfix i) (max 1 (len (cadr block))))) (body (cadr block)))
           (:instance s14-read-an-indexed-bank-survives-different-bank-write
             (addr (list bank layer time lane))
             (dst (nth 2 (tp-transaction (tp-decode block i) ram rom tape)))
             (value (nth 3 (tp-transaction (tp-decode block i) ram rom tape)))))
     :in-theory (union-theories '(s14-cache-bank-p car-cons cdr-cons
          (:e member-equal) (:e car) (:e cdr) (:e consp) (:e equal))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd m5d-partial-block-with-no-cache-destination-keeps-the-original-cache-word
   (implies (and (s14-cache-bank-p bank) (s14-body-does-not-write-bank (cadr block) bank))
     (equal (tp-read (list bank layer time lane) (s14-reference-span n i block ram rom tape) rom tape)
            (tp-read (list bank layer time lane) ram rom tape)))
   :hints (("Goal"
     :induct (s14-reference-span n i block ram rom tape)
     :in-theory (union-theories '(s14-reference-span
          m5d-step-in-cache-read-operand-prefix-preserves-the-selected-word)
       (theory 'minimal-theory))))))

(local
 (defthmd m5d-live-cache-readers-have-the-key-at-the-physical-mac-prefix
   (let* ((entry (s14-reset-layer-entry pos ell rom tape))
          (after-ingest (s14-layer-after-kv ell pos entry rom tape))
          (key (list bank layer time lane)))
     (implies (and (member-equal pc '(43 51)) (natp pos) (s14-cache-bank-p bank))
       (equal (tp-read key (m5d-computational-prefix-at-site pc index ell pos rom tape) rom tape)
              (tp-read key after-ingest rom tape))))
   :hints (("Goal"
     :cases ((equal pc 43))
     :use (m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
           m5d-score-mac-and-probability-difference-use-the-original-blocks
           m5d-weighted-value-mac-uses-the-original-attention-block
           m5d-read-mac-blocks-and-their-post-ingest-prefix-do-not-write-cache)
     :expand ((:free (a b r) (tp-run-plan (cons a b) r rom tape)))
     :in-theory (e/d (m5d-run-plan-append s14-layer-after-kv s14-layer-before-kv s14-cache-bank-p
                       m5d-partial-block-with-no-cache-destination-keeps-the-original-cache-word
                       s14-any-unwritten-array-survives-a-real-m1-plan)
                    (m5d-computational-prefix-at-site s14-body-does-not-write-bank
                     s14-plan-does-not-write-bank m5d-source-block m5d-layout m5d-region-blocks
                     tp-attend tp-layer tp-read take nth))
     :do-not-induct t))))

(defthmd m5d-live-pc43-and-pc51-cache-read-words-fit-the-signed16-lanes
  (implies (and (member-equal pc '(43 51)) (m5d-live-coordinate-p pc age i j k ell pos limit)
                (s14-cache-bank-p bank) (natp lane))
    (signed-byte-p 16
      (tp-read (list bank layer time lane)
        (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i j k) ell pos rom tape) rom tape)))
  :hints (("Goal"
    :use ((:instance m5d-live-cache-readers-have-the-key-at-the-physical-mac-prefix
            (index (m5d-pc-index pc ell pos i j k)))
          (:instance s14-reset-reached-ingested-kv-signed16 (b bank) (q lane)))
    :in-theory (e/d (m5d-live-coordinate-p m5d-hardware-coordinate-p)
                   (m5d-pc-index m5d-pc-dim m5d-pc-slot s14-reset-layer-entry s14-cache-bank-p
                    m5d-computational-prefix-at-site s14-layer-after-kv signed-byte-p))
    :do-not-induct t)))
