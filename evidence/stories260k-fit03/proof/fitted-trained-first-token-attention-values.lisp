; The first token has one causal value per head. The fitted attention
; calculation therefore presents the trained value vector at projection.
(in-package "SV")
(include-book "fitted-trained-first-layer-attention-cache-origin" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm ts-vtf-single-value-division-bits
 (let* ((word (loghead 16 source))
        (sum (ts-vdot-signed-update 0 1073741824 word)))
    (equal (loghead 16 (s14-div-result-word (loghead 64 (logext 56 sum)) 1073741824)) word))
 :rule-classes nil))
(local (defthmd ts-vtf-no-prior-key
 (ts-atape-prior-keys-p 7 0 7 0 pins prior)
 :hints (("Goal" :expand ((:free (h i) (ts-atape-prior-keys-p h 0 i 0 pins prior)))
  :in-theory (union-theories '(ts-atape-prior-keys-p ts-atape-prior-key-p (:e ts-adot-bounded)
      (:e ts-adot-first) (:e ts-adot-h) (:e ts-adot-j) (:e ts-adot-i) (:e equal)) (theory 'minimal-theory))
  :do-not-induct t))))
(local (defthmd ts-vtf-self-mass-and-head-sum
 (implies (and (ts-pt-origin 0 limit pins prior tape) (unsigned-byte-p 3 head))
  (and (equal (ts-pt-probability head 0 0 ram tape pins prior) 1073741824)
       (equal (ts-pt-denominator 1 head 0 ram tape pins prior) 1073741824)))
 :hints (("Goal" :use (ts-vtf-no-prior-key ts-pt-all-eight-heads-store-exact-unit-mass-at-the-first-token
    (:instance ts-pt-the-trained-tape-and-retained-keys-determine-the-first-layer-probabilities-and-nonzero-denominators
         (pos 0) (col 0)))
  :in-theory (union-theories '((:e ts-pt-end) (:e unsigned-byte-p) (:e <) (:e binary-+) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-vtf-first-model-word (column ram tape)
 (loghead 16 (ts-kwalk-model-word :v (ts-krd-row (logtail 3 column) (loghead 3 column)) 0 ram tape)))
(local (defthmd ts-vtf-first-token-coordinate
 (implies (unsigned-byte-p 6 column)
   (and (unsigned-byte-p 3 (logtail 3 column)) (unsigned-byte-p 3 (loghead 3 column))))
 :hints (("Goal" :in-theory (enable bitops::unsigned-byte-p-of-logtail bitops::unsigned-byte-p-of-loghead)))))
(defthmd ts-vtf-the-first-token-attention-output-is-exactly-the-original-trained-value-vector
 (let* ((end (ts-vnt-end 0)) (st (ts-mp-state-at end pins prior)))
  (implies (and (ts-pt-origin 0 limit pins prior tape) (unsigned-byte-p 6 column)
      (ts-nc-live-window-p end pins prior))
   (equal (ts-ac-source-word nil column st) (ts-vtf-first-model-word column ram tape))))
 :hints (("Goal" :use (ts-vtf-no-prior-key ts-vtf-first-token-coordinate
    ts-vtc-at-the-first-token-all-64-projection-lanes-are-determined-from-the-original-tape
    (:instance ts-vtf-self-mass-and-head-sum (head (logtail 3 column)))
    (:instance ts-vtc-the-first-layer-value-cache-at-accumulation-matches-its-original-trained-or-retained-word
      (pos 0) (col 0) (head (logtail 3 column)) (inner (loghead 3 column)))
    (:instance ts-vtf-single-value-division-bits
      (source (ts-kwalk-model-word :v (ts-krd-row (logtail 3 column) (loghead 3 column)) 0 ram tape))))
   :expand ((ts-vnt-weighted-value 1 (logtail 3 column) (loghead 3 column) 0 ram tape pins prior)
            (ts-vnt-weighted-value 0 (logtail 3 column) (loghead 3 column) 0 ram tape pins prior))
   :in-theory (union-theories '(ts-vnt-lane ts-vtf-first-model-word ts-kpage-reference (:e zp) (:e binary-+) (:e unsigned-byte-p) (:e equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
