; At the last original winner ISSUE, the retained winner is an unsigned token.
(in-package "ACL2")

(include-book "reference-fitted-scalar-token-winner" :dir :fit14-terminal-widths
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
  tp-reset (:e tp-reset) tp-read tp-run-plan tp-run-block tp-head tp-transaction tp-decode
  m5d-inflight m5d-reference-cache-shadows-through s14-reference-span (tau-system))))

(local
 (defthm m5d-final-winner-issue-has-the-literal-head-coordinates
   (implies (m5d-live-coordinate-p 102 2 511 0 0 ell pos limit)
     (and (equal ell 0) (natp pos)
          (equal (m5d-pc-index 102 ell pos 511 0 0) 1022)))
   :rule-classes nil
   :hints (("Goal"
     :in-theory (enable m5d-live-coordinate-p m5d-hardware-coordinate-p m5d-pc-dim
       m5d-pc-index m5d-flat-index m5d-within-block m5d-body-width m5d-layout
       m5d-source-block m5d-region-blocks m5d-local-blocks m5d-source-region
       tp-head tp-rms tp-block)
     :do-not-induct t))))

(local
 (defthmd m5d-final-winner-issue-selects-the-original-head-blocks
   (and (equal (m5d-source-block 102 0 pos) (s14-final-winner-block pos))
        (equal (take (car (m5d-layout 102)) (m5d-region-blocks 102 0 pos))
               (append (take 6 (tp-head pos)) (list (nth 6 (tp-head pos))))))
   :hints (("Goal"
     :in-theory (enable m5d-source-block m5d-region-blocks m5d-local-blocks m5d-source-region
       m5d-layout tp-head tp-rms tp-block s14-final-winner-block take nth nthcdr)
     :do-not-induct t))))

(local
 (defthmd m5d-final-winner-issue-prefix-is-the-trained-511-row-prefix
   (let* ((rom (stories260k-fixed-rom))
          (entry (s14-run-token-prefix (1+ pos) 0 nil rom tape)))
     (implies (natp pos)
       (equal (m5d-computational-prefix-at-site 102 1022 0 pos rom tape)
              (s14-trained-winner-prefix 511 pos entry tape))))
   :hints (("Goal"
     :use ((:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
             (pc 102) (index 1022) (ell 0) (rom (stories260k-fixed-rom)))
           m5d-final-winner-issue-selects-the-original-head-blocks
           (:instance s14-head-seeds-best-with-logit-zero-and-winner-with-index-zero
             (ram (s14-trained-logit-state pos
                     (s14-run-token-prefix (1+ pos) 0 nil (stories260k-fixed-rom) tape) tape))
             (rom (stories260k-fixed-rom))))
     :expand ((:free (blk st) (tp-run-plan (list blk) st (stories260k-fixed-rom) tape))
              (:free (st) (tp-run-plan nil st (stories260k-fixed-rom) tape)))
     :in-theory (e/d (m5d-run-plan-append s14-trained-logit-state s14-trained-winner-seed
                      s14-trained-winner-prefix)
                     (tp-run-plan tp-count s14-reference-span m5d-region-blocks take))
     :do-not-induct t))))

(local
 (defthmd m5d-final-winner-block-at-1022-decodes-the-retained-winner
   (equal (tp-decode (s14-final-winner-block pos) 1022)
          (list '(:winner (:winner) (:logit i) (:best) i (:winner))
                (list (cons 'ell 0) (cons 'pos pos) (cons 'i 511))))
   :hints (("Goal" :in-theory (enable s14-final-winner-block tp-block tp-decode)
     :do-not-induct t))))

(local
 (defthmd m5d-final-winner-block-reads-its-old-winner-as-argument-three
   (let* ((tx (tp-transaction (tp-decode (s14-final-winner-block pos) 1022) ram rom tape))
          (args (cadr tx)))
     (equal (cadr (nth 3 args)) (tp-read '(:winner) ram rom tape)))
   :hints (("Goal"
     :use m5d-final-winner-block-at-1022-decodes-the-retained-winner
     :in-theory (e/d (tp-transaction tp-args tp-address tp-indices tp-index tp-get nth)
                  (tp-read tp-value))
     :do-not-induct t))))

(defthmd m5d-reached-final-pc102-old-winner-is-an-unsigned-nine-bit-token
  (let* ((rom (stories260k-fixed-rom))
         (ref (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil)))
         (tape (tp-get :tape ref))
         (args (cadr (m5d-inflight rom ref))))
    (implies (and (m5d-live-coordinate-p 102 2 511 0 0 ell pos limit)
                  (equal (m5d-reference-cursor ref)
                         (m5d-logical-cursor (list 1 0 102 2 511 0 0 ell pos limit)))
                  (equal (len tape) (1+ limit)))
      (unsigned-byte-p 9 (cadr (nth 3 args)))))
  :hints (("Goal"
    :use (m5d-final-winner-issue-has-the-literal-head-coordinates
          m5d-final-winner-issue-selects-the-original-head-blocks
          (:instance m5d-every-original-reached-operation-uses-the-fitted-position-layer-and-block-prefix
            (pc 102) (age 2) (i 511) (j 0) (k 0) (rom (stories260k-fixed-rom)))
          (:instance m5d-final-winner-issue-prefix-is-the-trained-511-row-prefix
            (tape (tp-get :tape (car (m5d-reference-cache-shadows-through history edge
                   (stories260k-fixed-rom) (tp-reset) nil nil)))))
          (:instance m5d-final-winner-block-reads-its-old-winner-as-argument-three
            (rom (stories260k-fixed-rom))
            (tape (tp-get :tape (car (m5d-reference-cache-shadows-through history edge
                   (stories260k-fixed-rom) (tp-reset) nil nil))))
            (ram (m5d-computational-prefix-at-site 102 1022 0 pos (stories260k-fixed-rom)
                   (tp-get :tape (car (m5d-reference-cache-shadows-through history edge
                     (stories260k-fixed-rom) (tp-reset) nil nil)))) ))
          (:instance s14-every-reached-final-prefix-stores-a-u9-winning-token-and-its-signed40-maximum
            (n 511) (q 511)
            (tape (tp-get :tape (car (m5d-reference-cache-shadows-through history edge
                   (stories260k-fixed-rom) (tp-reset) nil nil))))
            (ram (s14-run-token-prefix (1+ pos) 0 nil (stories260k-fixed-rom)
                   (tp-get :tape (car (m5d-reference-cache-shadows-through history edge
                     (stories260k-fixed-rom) (tp-reset) nil nil)))) )))
    :in-theory (union-theories '(s14-head-winner-answer car-cons cdr-cons
          (:e natp) (:e <) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
