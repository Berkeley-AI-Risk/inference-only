; The output projection reads the same mapped attention plane written by
; normalization. Carry all 64 signed input lanes to its entry.
(in-package "SV")
(include-book "fitted-trained-attention-normalization-sweep" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm ts-vnp-low-sixteen-match-both-memory-views
 (equal (4vec-concat 16 (ts-ard-pack :att lo hi 0) 0)
        (4vec-concat 16 lo 0))))
(defthmd ts-vnp-the-output-projection-reads-the-low-sixteen-bits-of-the-same-physical-attention-word
 (equal (ts-ac-source-word nil column prior)
        (4vec-concat 16 (ts-ard-word :att column prior) 0))
 :hints (("Goal" :in-theory (union-theories '(ts-ac-source-word ts-ac-plane-word ts-ard-word ts-ard-plane-word
      ts-vnp-low-sixteen-match-both-memory-views (:e ts-ac-path) (:e ts-ard-path) (:e ts-ard-width) (:e equal))
   (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-vnp-low-sixteen-of-known-word
 (implies (integerp x)
  (equal (4vec-concat 16 x 0) (loghead 16 x)))
 :hints (("Goal" :in-theory (enable 4vec-concat)))))
(local (fgl::def-fgl-thm ts-vnp-normalized-word-is-a-defined-signed-lane
 (implies (integerp x)
  (and (unsigned-byte-p 16 (loghead 16 (loghead 56 x)))
       (equal (loghead 16 (loghead 56 x)) (loghead 16 x))
       (equal (logext 16 (loghead 16 x)) (logext 16 x))))
 :rule-classes nil))
(defthmd ts-vnp-all-64-normalized-attention-lanes-reach-the-output-projection-input
 (let* ((end (+ (ts-vwalk-span pos) 8192)) (out (ts-mp-state-at end pins prior))
        (quotient (s14-div-result-word
           (loghead 64 (logext 56 (ts-vdot-fold (1+ pos) (logtail 3 column) (loghead 3 column) ell prior)))
           (ts-ahead-word :sum 40 (logtail 3 column) prior)))
        (lane (ts-ac-source-word nil column out)))
  (implies (and (ts-vframe-entry-p ell pos limit pins prior) (ts-vdot-inputs-through 7 pos 7 ell pos prior)
        (ts-vns-heads-ready-p 8 prior) (ts-nc-live-window-p end pins prior) (unsigned-byte-p 6 column))
      (and (unsigned-byte-p 16 lane) (equal lane (loghead 16 quotient))
           (equal (logext 16 lane) (logext 16 quotient))
           (ts-resreg-state-p (ts-awalk-point 53 0 0 0 0 ell pos limit) (nth end pins) out))))
 :hints (("Goal" :use (
    (:instance ts-vns-value-accumulation-and-8192-normalization-clocks-reach-the-original-weighted-average-vector (probe column))
    (:instance ts-vnp-the-output-projection-reads-the-low-sixteen-bits-of-the-same-physical-attention-word
       (prior (ts-mp-state-at (+ (ts-vwalk-span pos) 8192) pins prior)))
    (:instance ts-vnp-low-sixteen-of-known-word
      (x (ts-vns-fold-result column ell pos prior)))
    (:instance ts-vnp-normalized-word-is-a-defined-signed-lane
       (x (s14-div-result-word (loghead 64 (logext 56 (ts-vdot-fold (1+ pos) (logtail 3 column) (loghead 3 column) ell prior)))
           (ts-ahead-word :sum 40 (logtail 3 column) prior))))
    (:instance bitops::unsigned-byte-p-incr (acl2::a 6) (acl2::b 9) (acl2::x column)))
   :in-theory (union-theories '(ts-vns-fold-result unsigned-byte-p integer-range-p
       (:t loghead) (:t s14-div-result-word) (:e expt) (:e natp) (:e <) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
