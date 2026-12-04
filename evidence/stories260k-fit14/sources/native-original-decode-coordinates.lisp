; Check that the literal reference decoder exposes the instruction template
; used by the fitted operand proofs, with the same five address counters.
(in-package "SV")

(include-book "native-scratch-cold-fetch" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-clock-source" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defund s14-original-source-instruction-matches-pc-template-p (pc ell pos)
   (equal (nth (acl2::m5d-within-block pc) (cadr (acl2::m5d-source-block pc ell pos)))
          (nth pc *s14-pc-insns*))))

(local
 (defun s14-original-source-pcs-match-templates-p (n ell pos)
   (or (zp n)
       (and (s14-original-source-instruction-matches-pc-template-p (1- n) ell pos)
            (s14-original-source-pcs-match-templates-p (1- n) ell pos)))))

(local
 (defun s14-original-source-layers-match-templates-p (n pos)
   (or (zp n)
       (and (s14-original-source-pcs-match-templates-p 104 (1- n) pos)
            (s14-original-source-layers-match-templates-p (1- n) pos)))))

(local
 (defun s14-original-source-positions-match-templates-p (n)
   (or (zp n)
       (and (s14-original-source-layers-match-templates-p 5 (1- n))
            (s14-original-source-positions-match-templates-p (1- n))))))

(local (assert-event (s14-original-source-positions-match-templates-p 128)))

(local
 (defthmd s14-original-template-positions-cover-any-legal-position
   (implies (and (natp n) (natp pos) (< pos n) (s14-original-source-positions-match-templates-p n))
     (s14-original-source-layers-match-templates-p 5 pos))
   :hints (("Goal" :induct (s14-original-source-positions-match-templates-p n)))))

(local
 (defthmd s14-original-template-layers-cover-any-legal-layer
   (implies (and (natp n) (natp ell) (< ell n) (s14-original-source-layers-match-templates-p n pos))
     (s14-original-source-pcs-match-templates-p 104 ell pos))
   :hints (("Goal" :induct (s14-original-source-layers-match-templates-p n pos)))))

(local
 (defthmd s14-original-template-pcs-cover-any-legal-pc
   (implies (and (natp n) (natp pc) (< pc n) (s14-original-source-pcs-match-templates-p n ell pos))
     (s14-original-source-instruction-matches-pc-template-p pc ell pos))
   :hints (("Goal" :induct (s14-original-source-pcs-match-templates-p n ell pos)))))

(local
 (defthmd s14-original-m1-loop-bindings-match-five-fitted-counters
   (let* ((block (acl2::m5d-source-block pc ell pos)) (dims (car block))
          (original (list* (cons 'acl2::ell ell) (cons 'acl2::pos pos)
                           (acl2::m5d-loop-bindings dims i j k)))
          (template (s14-scratch-logical-counter-inputs (list pc i j k ell pos))))
     (implies (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
       (s14-scratch-two-counter-envs-match template original)))
   :hints (("Goal"
     :in-theory (e/d (acl2::m5d-live-coordinate-p acl2::m5d-pc-dim acl2::m5d-loop-bindings
                      s14-scratch-two-counter-envs-match s14-scratch-logical-counter-inputs
                      acl2::tp-get pairlis$ assoc-equal)
                    (acl2::m5d-source-block acl2::m5d-pc-slot acl2::m5d-hardware-coordinate-p))
     :do-not-induct t))))

(local
 (defthmd s14-live-source-coordinate-supplies-the-template-indices
   (implies (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
     (and (natp pc) (< pc 104) (natp ell) (< ell 5) (natp pos) (< pos 128)))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::m5d-live-coordinate-p acl2::m5d-hardware-coordinate-p)
                  (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-legal-original-source-instructions-match-the-template
   (implies (and (natp pc) (< pc 104) (natp ell) (< ell 5) (natp pos) (< pos 128))
     (equal (nth (acl2::m5d-within-block pc) (cadr (acl2::m5d-source-block pc ell pos)))
            (nth pc *s14-pc-insns*)))
   :hints (("Goal"
     :use ((:instance s14-original-template-positions-cover-any-legal-position (n 128))
           (:instance s14-original-template-layers-cover-any-legal-layer (n 5))
           (:instance s14-original-template-pcs-cover-any-legal-pc (n 104)))
     :in-theory (union-theories '(s14-original-source-instruction-matches-pc-template-p
                  (:e s14-original-source-positions-match-templates-p) (:e natp) (:e <))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-literal-original-live-decode-matches-the-fitted-instruction-and-address-counters
  (let* ((block (acl2::m5d-source-block pc ell pos))
         (decoded (acl2::tp-decode block (acl2::m5d-pc-index pc ell pos i j k)))
         (template (s14-scratch-logical-counter-inputs (list pc i j k ell pos))))
    (implies (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
      (and (equal (car decoded) (nth pc *s14-pc-insns*))
           (s14-scratch-two-counter-envs-match template (cadr decoded)))))
  :hints (("Goal"
    :use ((:instance acl2::m5d-literal-m1-decode-uses-the-physical-indices-layer-and-position
             (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k)
             (acl2::ell ell) (acl2::pos pos) (acl2::limit limit))
          s14-live-source-coordinate-supplies-the-template-indices
          s14-legal-original-source-instructions-match-the-template
          s14-original-m1-loop-bindings-match-five-fitted-counters)
    :in-theory (union-theories '(car-cons cdr-cons (:e car) (:e cdr) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
