(in-package "ACL2")

(include-book "reference-fitted-region-prefix/reference-fitted-region-prefix" :dir :fit14-source-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reached-attention/reached-attention" :dir :fit14-source-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "source-reference-cache-schedule" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-attention-cache-operand" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-running-divisor-delivery" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; The numerical reference cache holds signed 16-bit values after ingest.
; Both attention products read those values before any later cache write.

(defthmd s260-cache-width-attention-block-is-after-ingest-and-has-no-cache-write
  (implies (and (member-equal pc '(43 51)) (s14-cache-bank-p bank))
           (and (equal (m5d-source-block pc ell pos) (nth (if (equal pc 43) 3 7) (tp-attend ell pos)))
                (s14-body-does-not-write-bank (cadr (m5d-source-block pc ell pos)) bank)
                (s14-plan-does-not-write-bank (take (if (equal pc 43) 2 6) (cdr (tp-attend ell pos))) bank)
                (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos))
                       (append (take 15 (tp-layer ell pos)) (list (car (tp-attend ell pos)))
                               (take (if (equal pc 43) 2 6) (cdr (tp-attend ell pos)))))))
  :hints (("Goal" :cases ((equal pc 43))
           :in-theory (enable m5d-source-block m5d-region-blocks m5d-source-region m5d-layout m5d-local-blocks
                     tp-layer tp-rms tp-project tp-rope tp-attend tp-block nth nthcdr take
                     s14-plan-does-not-write-bank s14-body-does-not-write-bank s14-cache-bank-p)
           :do-not-induct t)))

(defthmd s260-indexed-cache-read-frames-a-reference-block-prefix
  (implies (and (s14-cache-bank-p (car addr)) (consp (cdr addr))
                (s14-body-does-not-write-bank (cadr block) (car addr)))
           (equal (tp-read addr (s14-reference-span n i block ram rom tape) rom tape)
                  (tp-read addr ram rom tape)))
  :hints (("Goal" :induct (s14-reference-span n i block ram rom tape)
           :in-theory (e/d (s14-reference-span) (tp-read tp-write tp-transaction tp-decode)))
          ("Subgoal *1/2" :use
            ((:instance s14-m1-decode-and-transaction-preserve-destination-bank)
             (:instance sv::s260-template-without-cache-bank-excludes-a-selected-instruction-destination
               (sv::i (mod (nfix i) (max 1 (len (cadr block)))))
               (sv::bank (car addr)) (sv::body (cadr block)))
             (:instance s14-read-an-indexed-bank-survives-different-bank-write
               (dst (nth 2 (tp-transaction (tp-decode block i) ram rom tape)))
               (value (nth 3 (tp-transaction (tp-decode block i) ram rom tape)))))
           :in-theory (e/d (s14-reference-span s14-cache-bank-p)
                           (tp-read tp-write tp-decode tp-transaction s14-body-does-not-write-bank)))))

(defthmd s260-cache-word-retains-the-ingested-value-through-both-attention-read-prefixes
  (b* ((entry (s14-reset-layer-entry pos ell rom tape))
       (after-kv (s14-layer-after-kv ell pos entry rom tape)))
    (implies (and (member-equal pc '(43 51)) (natp pos) (s14-cache-bank-p (car addr)) (consp (cdr addr)))
             (equal (tp-read addr (m5d-computational-prefix-at-site pc index ell pos rom tape) rom tape)
                    (tp-read addr after-kv rom tape))))
  :hints (("Goal" :cases ((equal pc 43)) :use
            (m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
             (:instance s260-cache-width-attention-block-is-after-ingest-and-has-no-cache-write (bank (car addr)))
             (:instance s260-indexed-cache-read-frames-a-reference-block-prefix
               (block (m5d-source-block pc ell pos)) (n index) (i 0)
               (ram (tp-run-plan (take (if (equal pc 43) 2 6) (cdr (tp-attend ell pos)))
                      (s14-layer-after-kv ell pos (s14-reset-layer-entry pos ell rom tape) rom tape) rom tape)))
             (:instance s14-any-unwritten-array-survives-a-real-m1-plan
               (plan (take (if (equal pc 43) 2 6) (cdr (tp-attend ell pos))))
               (ram (s14-layer-after-kv ell pos (s14-reset-layer-entry pos ell rom tape) rom tape))))
           :expand ((:free (b p r) (tp-run-plan (cons b p) r rom tape))
                    (:free (r) (tp-run-plan nil r rom tape)))
           :in-theory (e/d (s14-layer-after-kv s14-layer-before-kv m5d-run-plan-append s14-cache-bank-p)
                           (tp-layer tp-attend tp-run-plan tp-run-block tp-read tp-count
                            s14-reference-span s14-reset-layer-entry m5d-source-block m5d-region-blocks take))
           :do-not-induct t)))

(defthmd s260-cache-words-are-signed16-at-the-fitted-attention-product-sites
  (b* ((addr (list bank layer time coord))
       (ram (m5d-computational-prefix-at-site pc index ell pos rom tape)))
    (implies (and (member-equal pc '(43 51)) (s14-cache-bank-p bank)
                  (natp ell) (< ell 5) (natp pos) (< pos 128) (natp coord))
             (signed-byte-p 16 (tp-read addr ram rom tape))))
  :hints (("Goal" :use
             ((:instance s260-cache-word-retains-the-ingested-value-through-both-attention-read-prefixes
               (addr (list bank layer time coord)))
              (:instance s14-reset-reached-ingested-kv-signed16 (b bank) (q coord)))
           :in-theory (disable tp-read s14-layer-after-kv s14-reset-layer-entry
                               m5d-computational-prefix-at-site signed-byte-p))))

(local (include-book "arithmetic-3/floor-mod/floor-mod" :dir :system))

(defthmd sv::s260-the-attention-cache-coordinate-is-natural
  (natp (acl2::tp-index '(acl2::kvcoord acl2::i acl2::k) (sv::s260-reference-index-env sv::i sv::j sv::k sv::ell sv::pos)))
  :hints (("Goal" :use (:instance acl2::floor-nonnegative-1 (acl2::x (nfix sv::i)) (acl2::y 2))
           :in-theory (e/d (acl2::tp-index acl2::tp-get sv::s260-reference-index-env)
                                 (floor)))))

(defthmd sv::s260-all-model-attention-cache-arguments-are-signed16-on-the-legal-source-coordinates
  (b* ((sv::pc (nth 2 sv::q))
       (sv::tx (sv::s260-trained-coordinate-transaction sv::q sv::tape)))
    (implies (and (sv::s14-progress-domain sv::q) (member-equal sv::pc '(43 51)))
             (signed-byte-p 16 (cadr (nth 2 (cadr sv::tx))))))
  :hints (("Goal" :cases ((equal (nth 2 sv::q) 43)) :do-not '(preprocess) :use
            (sv::s260-source-legal-registers-identify-live-coordinates
             (:instance sv::s260-the-attention-cache-coordinate-is-natural
               (sv::i (nth 4 sv::q)) (sv::j (nth 5 sv::q)) (sv::k (nth 6 sv::q)) (sv::ell (nth 7 sv::q)) (sv::pos 0))
             (:instance sv::s260-attention-products-resolve-their-cache-key-from-head-time-coordinate-and-layer
               (sv::pc (nth 2 sv::q)) (sv::i (nth 4 sv::q)) (sv::j (nth 5 sv::q)) (sv::k (nth 6 sv::q)) (sv::ell (nth 7 sv::q)) (sv::pos (nth 8 sv::q))
               (sv::ram (sv::s260-trained-prefix-ram (nth 2 sv::q) (nth 4 sv::q) (nth 5 sv::q) (nth 6 sv::q) (nth 7 sv::q) (nth 8 sv::q) sv::tape))
               (sv::rom (acl2::stories260k-fixed-rom)))
             (:instance acl2::s260-cache-words-are-signed16-at-the-fitted-attention-product-sites
               (acl2::pc (nth 2 sv::q)) (acl2::ell (nth 7 sv::q)) (acl2::pos (nth 8 sv::q))
               (acl2::bank (if (equal (nth 2 sv::q) 43) :kc :vc))
               (acl2::layer (nfix (nth 7 sv::q))) (acl2::time (nfix (nth 5 sv::q)))
               (acl2::coord (acl2::tp-index '(acl2::kvcoord acl2::i acl2::k)
                             (sv::s260-reference-index-env (nth 4 sv::q) (nth 5 sv::q) (nth 6 sv::q) (nth 7 sv::q) 0)))
               (acl2::index (acl2::m5d-pc-index (nth 2 sv::q) (nth 7 sv::q) (nth 8 sv::q) (nth 4 sv::q) (nth 5 sv::q) (nth 6 sv::q)))
               (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape sv::tape)))
           :in-theory (union-theories
             '(sv::s260-attention-cache-key sv::s260-trained-coordinate-transaction
               sv::s260-trained-prefix-ram sv::s260-trained-tensors-are-the-original-trained-rom
               acl2::s14-cache-bank-p acl2::m5d-live-coordinate-p acl2::m5d-hardware-coordinate-p
               member-equal natp sv::s260-run-nth-cons car-cons cdr-cons (:e equal) (:e zp) (:e binary-+))
             (theory 'minimal-theory)))))
