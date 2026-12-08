(in-package "ACL2")

(include-book "source-model-projection-prefix" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "stage-47/trained-logits/trained-logits" :dir :fit14-model-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthm s260-live-logit-mac-uses-the-final-row-and-column
 (implies (m5d-live-coordinate-p 99 age i j k ell pos limit)
   (and (equal ell 0) (natp pos) (natp i) (< i 512) (natp j) (< j 64)
        (equal (m5d-pc-index 99 ell pos i j k) (+ (* 64 i) j))))
 :hints (("Goal" :in-theory (e/d (m5d-live-coordinate-p m5d-hardware-coordinate-p m5d-pc-index m5d-flat-index m5d-pc-dim
             m5d-body-width m5d-within-block m5d-layout m5d-source-block m5d-local-blocks m5d-region-blocks
             m5d-source-region tp-head tp-rms tp-block)
         (m5d-pc-slot)) :do-not-induct t)) :rule-classes nil)
(defthmd s260-live-logit-mac-starts-after-five-head-blocks
 (and (equal (m5d-source-block 99 0 pos) (nth 5 (tp-head pos)))
      (equal (take (car (m5d-layout 99)) (m5d-region-blocks 99 0 pos)) (take 5 (tp-head pos)))
      (equal (take 5 (tp-head pos))
         (append (tp-rms :final :x 64 0 pos) (list (car (tp-project :emb :n :logit 512 64 1 0 pos))))))
 :hints (("Goal" :in-theory (enable m5d-layout m5d-source-block m5d-local-blocks m5d-region-blocks m5d-source-region
             tp-head tp-rms tp-project tp-block nth nthcdr take)
    :do-not-induct t)))

(defthmd s260-the-a16-source-span-at-its-first-index-is-a16
 (implies (and (posp n) (s14-a16-source-span-p n j src ram rom tape))
          (signed-byte-p 16 (tp-read (list src j) ram rom tape)))
 :hints (("Goal" :expand ((s14-a16-source-span-p n j src ram rom tape)) :in-theory (disable signed-byte-p tp-read))))
(defthmd s260-clearing-logits-and-earlier-vocabulary-rows-leave-the-current-dot-and-inputs-ready
 (let* ((rom (stories260k-fixed-rom)) (normal (tp-run-plan (tp-rms :final :x 64 0 pos) ram (stories260k-fixed-rom) tape)) (seed (s14-project-rows-run i 0 :emb :n :logit 512 64 1 0 pos (s14-reference-span 512 0 (car (tp-project :emb :n :logit 512 64 1 0 pos)) (tp-run-plan (tp-rms :final :x 64 0 pos) ram (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape)))
  (implies (and (natp i) (< i 512))
    (and (equal (tp-read (list :logit i) seed rom tape) 0)
         (equal (s14-project-terms n j :emb :n 0 i seed rom tape)
                (s14-project-terms n j :emb :n 0 i normal rom tape)))))
 :hints (("Goal" :do-not '(preprocess) :use (
   (:instance s14-clear-span-every-projection-coordinate (q i) (i 0) (n 512) (w :emb) (src :n) (dst :logit) (rows 512) (cols 64) (div 1) (ell 0) (ram (tp-run-plan (tp-rms :final :x 64 0 pos) ram (stories260k-fixed-rom) tape)) (rom (stories260k-fixed-rom)))
   (:instance s14-clear-span-preserves-every-project-input (q i) (i 0) (n 512) (p n) (w :emb) (src :n) (dst :logit) (rows 512) (cols 64) (div 1) (ell 0) (ram (tp-run-plan (tp-rms :final :x 64 0 pos) ram (stories260k-fixed-rom) tape)) (rom (stories260k-fixed-rom)))
   (:instance s14-all-projection-rows-compute-their-own-dot (q i) (r 0) (n i) (w :emb) (src :n) (dst :logit) (rows 512) (cols 64) (div 1) (ell 0) (ram (s14-reference-span 512 0 (car (tp-project :emb :n :logit 512 64 1 0 pos)) (tp-run-plan (tp-rms :final :x 64 0 pos) ram (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape)) (rom (stories260k-fixed-rom)))
   (:instance s260-the-earlier-projection-rows-preserve-the-source-vector (q i) (r 0) (n i) (p n) (k j) (w :emb) (src :n) (dst :logit) (rows 512) (cols 64) (div 1) (ell 0) (ram (s14-reference-span 512 0 (car (tp-project :emb :n :logit 512 64 1 0 pos)) (tp-run-plan (tp-rms :final :x 64 0 pos) ram (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape)) (rom (stories260k-fixed-rom))))
   :in-theory (e/d (member-equal)
           (stories260k-fixed-rom (:e stories260k-fixed-rom) tp-read tp-project tp-rms tp-run-plan
            s14-reference-span s14-project-rows-run s14-project-terms s14-dot-scan)) :do-not-induct t)))

(defthmd s260-the-final-normalized-vector-provides-all-a16-prefixes
 (and (implies (and (natp j) (< j 64))
        (signed-byte-p 16 (tp-read (list :n j) (tp-run-plan (tp-rms :final :x 64 0 pos) ram (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape)))
      (implies (and (natp j) (<= j 64))
       (s14-dot-inputsp (s14-project-terms j 0 :emb :n 0 i (tp-run-plan (tp-rms :final :x 64 0 pos) ram (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape) 10 16)))
 :hints (("Goal" :do-not '(preprocess) :use
    ((:instance s14-rms-entire-output-span-is-a16 (n 1) (j j) (gain :final) (ell 0) (rom (stories260k-fixed-rom)))
     (:instance s14-rms-entire-output-span-is-a16 (n j) (j 0) (gain :final) (ell 0) (rom (stories260k-fixed-rom)))
     (:instance s260-the-a16-source-span-at-its-first-index-is-a16 (n 1) (src :n) (ram (tp-run-plan (tp-rms :final :x 64 0 pos) ram (stories260k-fixed-rom) tape)) (rom (stories260k-fixed-rom)))
     (:instance s14-fixed-w10-row-needs-only-the-activation-bound (n j) (j 0) (w :emb) (src :n) (ell 0) (r i) (ram (tp-run-plan (tp-rms :final :x 64 0 pos) ram (stories260k-fixed-rom) tape))))
   :in-theory (union-theories '(natp member-equal (:e member-equal) (:e equal) (:e posp) (:e <) unicity-of-0)
          (theory 'minimal-theory)))))
(defthmd s260-each-tied-logit-prefix-reads-a-signed40-dot-and-signed16-activation
 (let* ((rom (stories260k-fixed-rom)) (at (s14-reference-span j (* 64 i) (cadr (tp-project :emb :n :logit 512 64 1 0 pos)) (s14-project-rows-run i 0 :emb :n :logit 512 64 1 0 pos (s14-reference-span 512 0 (car (tp-project :emb :n :logit 512 64 1 0 pos)) (tp-run-plan (tp-rms :final :x 64 0 pos) ram (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape) rom tape)))
  (implies (and (natp i) (< i 512) (natp j) (< j 64))
     (and (signed-byte-p 40 (tp-read (list :logit i) at rom tape))
          (signed-byte-p 16 (tp-read (list :n j) at rom tape)))))
 :hints (("Goal" :do-not '(preprocess) :use (
    (:instance s260-clearing-logits-and-earlier-vocabulary-rows-leave-the-current-dot-and-inputs-ready (n j) (j 0))
    (:instance s260-clearing-logits-and-earlier-vocabulary-rows-leave-the-current-dot-and-inputs-ready (n 1))
    s260-the-final-normalized-vector-provides-all-a16-prefixes
    (:instance s14-projection-row-preserves-all-inputs-and-other-output-coordinates
        (n j) (j 0) (p 1) (k j) (q i) (r i) (w :emb) (src :n) (dst :logit) (rows 512) (cols 64) (div 1) (ell 0) (ram (s14-project-rows-run i 0 :emb :n :logit 512 64 1 0 pos (s14-reference-span 512 0 (car (tp-project :emb :n :logit 512 64 1 0 pos)) (tp-run-plan (tp-rms :final :x 64 0 pos) ram (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape)) (rom (stories260k-fixed-rom)))
    (:instance s14-real-m1-projection-row-prefix-fits-the-40-bit-bank
       (n j) (r i) (w :emb) (src :n) (dst :logit) (rows 512) (cols 64) (div 1) (ell 0) (ram (s14-project-rows-run i 0 :emb :n :logit 512 64 1 0 pos (s14-reference-span 512 0 (car (tp-project :emb :n :logit 512 64 1 0 pos)) (tp-run-plan (tp-rms :final :x 64 0 pos) ram (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape)) (rom (stories260k-fixed-rom)))
    (:instance s260-projection-terms-at-one-column-have-the-source-value (src :n) (w :emb) (ell 0) (q i) (rom (stories260k-fixed-rom))
       (ram (s14-reference-span j (* 64 i) (cadr (tp-project :emb :n :logit 512 64 1 0 pos)) (s14-project-rows-run i 0 :emb :n :logit 512 64 1 0 pos (s14-reference-span 512 0 (car (tp-project :emb :n :logit 512 64 1 0 pos)) (tp-run-plan (tp-rms :final :x 64 0 pos) ram (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape)))
    (:instance s260-projection-terms-at-one-column-have-the-source-value (src :n) (w :emb) (ell 0) (q i) (rom (stories260k-fixed-rom)) (ram (tp-run-plan (tp-rms :final :x 64 0 pos) ram (stories260k-fixed-rom) tape))))
   :in-theory (e/d (member-equal) (stories260k-fixed-rom (:e stories260k-fixed-rom) tp-read tp-project tp-rms tp-run-plan
               s14-reference-span s14-project-rows-run s14-project-terms s14-dot-scan signed-byte-p)) :do-not-induct t)))

(defthmd s260-the-logit-clear-block-computes-the-512-assigned-zeroes
 (equal (tp-run-plan (list (car (tp-project :emb :n :logit 512 64 1 0 pos))) normal rom tape)
        (s14-reference-span 512 0 (car (tp-project :emb :n :logit 512 64 1 0 pos)) normal rom tape))
 :hints (("Goal" :use ((:instance s14-project-clear-and-mac-counts (w :emb) (src :n) (dst :logit) (rows 512) (cols 64) (div 1) (ell 0)))
    :expand ((tp-run-plan (list (car (tp-project :emb :n :logit 512 64 1 0 pos))) normal rom tape) (:free (st) (tp-run-plan nil st rom tape)))
    :in-theory (e/d (s14-reference-span-is-the-m1-block-suffix)
                   (s14-reference-span tp-run-plan tp-run-block tp-count tp-project)) :do-not-induct t)))
(defthmd s260-head-plan-prefix-for-logit-mac
 (equal (take 5 (m5d-region-blocks 99 0 pos))
        (append (tp-rms :final :x 64 0 pos) (list (car (tp-project :emb :n :logit 512 64 1 0 pos)))))
 :hints (("Goal" :use (s260-live-logit-mac-starts-after-five-head-blocks)
    :in-theory (union-theories '((:e m5d-layout) (:e car)) (theory 'minimal-theory)))))
(defthmd s260-the-tied-logit-prefix-runs-after-final-rms-and-logit-clear
 (let* ((rom (stories260k-fixed-rom)) (ram (s14-run-token-prefix (1+ pos) 0 nil rom tape)))
  (implies (natp pos)
    (equal (m5d-computational-prefix-at-site 99 index 0 pos rom tape)
           (s14-reference-span index 0 (cadr (tp-project :emb :n :logit 512 64 1 0 pos)) (s14-reference-span 512 0 (car (tp-project :emb :n :logit 512 64 1 0 pos)) (tp-run-plan (tp-rms :final :x 64 0 pos) ram (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape) rom tape))))
 :hints (("Goal" :do-not '(preprocess) :use
   ((:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
       (pc 99) (ell 0) (rom (stories260k-fixed-rom))))
    :in-theory (union-theories '(m5d-run-plan-append s260-head-plan-prefix-for-logit-mac s260-live-logit-mac-starts-after-five-head-blocks
             s14-tied-embedding-span-is-the-real-projection s260-the-logit-clear-block-computes-the-512-assigned-zeroes
             natp (:e m5d-layout) (:e car) (:e equal) (:e <) (:e natp) car-cons cdr-cons)
            (theory 'minimal-theory))
    :do-not-induct t)))
(defthmd s260-the-reached-logit-mac-reads-signed40-and-signed16
 (let* ((rom (stories260k-fixed-rom)) (ix (m5d-pc-index 99 ell pos i j k))
        (state (m5d-computational-prefix-at-site 99 ix ell pos rom tape)))
  (implies (m5d-live-coordinate-p 99 age i j k ell pos limit)
      (and (natp i) (natp j) (signed-byte-p 40 (tp-read (list :logit i) state rom tape))
                            (signed-byte-p 16 (tp-read (list :n j) state rom tape)))))
 :hints (("Goal" :do-not '(preprocess) :use
     (s260-live-logit-mac-uses-the-final-row-and-column
      (:instance s260-the-tied-logit-prefix-runs-after-final-rms-and-logit-clear (index (m5d-pc-index 99 ell pos i j k)))
      (:instance s260-each-tied-logit-prefix-reads-a-signed40-dot-and-signed16-activation
         (ram (s14-run-token-prefix (1+ pos) 0 nil (stories260k-fixed-rom) tape)))
      (:instance s14-reference-span-split (n (* 64 i)) (m j) (i 0) (block (cadr (tp-project :emb :n :logit 512 64 1 0 pos))) (rom (stories260k-fixed-rom))
       (ram (s14-reference-span 512 0 (car (tp-project :emb :n :logit 512 64 1 0 pos)) (tp-run-plan (tp-rms :final :x 64 0 pos) (s14-run-token-prefix (1+ pos) 0 nil (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape)))
      (:instance s14-projection-grouping-preserves-the-real-block-order
         (n i) (r 0) (w :emb) (src :n) (dst :logit) (rows 512) (cols 64) (div 1) (ell 0) (rom (stories260k-fixed-rom))
         (ram (s14-reference-span 512 0 (car (tp-project :emb :n :logit 512 64 1 0 pos)) (tp-run-plan (tp-rms :final :x 64 0 pos) (s14-run-token-prefix (1+ pos) 0 nil (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape))))
   :in-theory (e/d (natp) (stories260k-fixed-rom (:e stories260k-fixed-rom) tp-read signed-byte-p
      m5d-computational-prefix-at-site m5d-live-coordinate-p m5d-pc-index tp-rms tp-run-plan tp-project tp-head
      s14-run-token-prefix s14-reference-span s14-project-rows-run))
   :do-not-induct t)))
