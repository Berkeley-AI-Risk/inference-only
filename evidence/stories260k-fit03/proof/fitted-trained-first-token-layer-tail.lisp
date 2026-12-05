; Carry the first trained attention result through the remainder of the
; first layer, conditional on the reference residual at projection entry.
(in-package "SV")
(include-book "fitted-trained-first-token-reference-attention" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (acl2::set-slow-alist-action nil))

(defun ts-vtr-first-layer-end () (+ (ts-vnt-end 0) 410384))
(local (defthmd ts-vtr-first-layer-domain
 (implies (ts-pt-origin 0 limit pins prior tape)
  (ts-midrms-domain 59 0 0 limit))
 :hints (("Goal" :in-theory (union-theories '(ts-pt-origin ts-kwalk-tape-entry-p ts-midrms-domain
   (:e member-equal) (:e unsigned-byte-p) (:e <) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-vtr-first-layer-time
 (and (natp (ts-vnt-end 0)) (natp (ts-vtr-first-layer-end))
      (<= (ts-vnt-end 0) (ts-vtr-first-layer-end)))
 :hints (("Goal" :in-theory (union-theories '((:e ts-vnt-end) (:e ts-vtr-first-layer-end)
        (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-vtr-first-layer-pin-shift
 (and (equal (nth 0 (nthcdr (ts-vnt-end 0) pins)) (nth (ts-vnt-end 0) pins))
      (equal (nth 410384 (nthcdr (ts-vnt-end 0) pins)) (nth (ts-vtr-first-layer-end) pins)))
 :hints (("Goal" :in-theory (e/d (acl2::nth-of-nthcdr ts-vtr-first-layer-end) (nth nthcdr))))))
(defthmd ts-vtr-the-first-trained-layer-completes-from-the-tape-and-its-reference-residual-at-attention-exit
 (let* ((start (ts-vnt-end 0)) (end (ts-vtr-first-layer-end))
        (st (ts-mp-state-at start pins prior)) (out (ts-mp-state-at end pins prior))
        (layer (ts-qjoin-embedded 0 ram tape))
        (before (ts-fj-layer-state 24 0 0 layer tape))
        (after (acl2::tp-run-plan (acl2::tp-layer 0 0) layer (acl2::stories260k-fixed-rom) tape)))
  (implies (and (ts-pt-origin 0 limit pins prior tape) (ts-nc-live-window-p end pins prior)
           (ts-ref-x-ram-agrees-p st before tape))
   (and (ts-ref-x-ram-agrees-p out after tape) (ts-pv-output-agrees-p out after tape)
        (ts-tailroot-state-p (ts-pc-coordinate 89 8 63 0 0 limit) (nth end pins) out))))
 :hints (("Goal" :use (ts-vtr-first-layer-domain ts-vtr-first-layer-time ts-vtr-first-layer-pin-shift
    ts-vtr-at-the-first-output-projection-the-whole-input-vector-is-the-reference-attention-vector
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-vtr-first-layer-end)) (i (ts-vnt-end 0)))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-vnt-end 0)) (n 410384))
    (:instance ts-layerend-the-410384-clock-tail-of-each-trained-layer-reaches-the-next-layer-position-or-final-normalization
      (ell 0) (pos 0) (ram (ts-qjoin-embedded 0 ram tape))
      (pins (nthcdr (ts-vnt-end 0) pins)) (prior (ts-mp-state-at (ts-vnt-end 0) pins prior))))
  :in-theory (union-theories '(ts-vtr-first-layer-end ts-vtr-first-layer-pin-shift
    ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (:e ts-vnt-end) (:e natp) (:e binary-+) (:e <) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
