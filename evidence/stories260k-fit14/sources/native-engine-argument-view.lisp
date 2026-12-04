(in-package "SV")
(include-book "native-slow-clock-execution" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "slow-clock-cursor-schedule" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-engine-old-cursor-terms-are-the-selected-delayed-words
   (equal (svexlist-eval (m5d-vg-prior-terms rows) env)
          (s14-public-read-fields rows env))
   :hints (("Goal" :induct (m5d-vg-prior-terms rows)
     :in-theory (e/d (m5d-vg-prior-terms s14-public-read-fields svexlist-eval)
                    (s14-public-previous-term))))))

(defthmd s14-native-prior-cursor-terms-read-the-actual-ten-cursor-fields
 (equal (svexlist-eval (m5d-vg-prior-terms *m5d-vg-cursor-fields*) (s14-public-native-base rst rx prior))
        (m5d-vg-cursor-view prior))
 :hints (("Goal" :use (m5d-vg-view-reads-the-actual-prior-registers
      (:instance s14-engine-old-cursor-terms-are-the-selected-delayed-words
          (rows *m5d-vg-cursor-fields*) (env (s14-public-native-base rst rx prior))))
    :in-theory (union-theories '(m5d-vg-cursor-view) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-native-engine-individual-delayed-argument
 (implies (and (natp n) (< n (len terms)))
   (equal (svex-eval (nth n terms) env) (nth n (svexlist-eval terms env))))
 :hints (("Goal" :induct (nth n terms) :in-theory (enable svexlist-eval nth))))

(local
 (defthmd s14-actual-input-bindings-for-the-fitted-operation-decoder
  (equal (svex-alist-eval (m5d-vg-decoder-bindings) (s14-public-native-base rst rx prior))
         (list (cons "pc" (nth 2 (m5d-vg-cursor-view prior)))
               (cons "pos" (nth 8 (m5d-vg-cursor-view prior)))))
  :hints (("Goal"
   :use (s14-native-prior-cursor-terms-read-the-actual-ten-cursor-fields)
   :in-theory (union-theories '(m5d-vg-decoder-bindings svex-alist-eval s14-native-engine-individual-delayed-argument
             (:e len) (:e endp) (:e m5d-vg-prior-terms) (:e natp) (:e <)
             car-cons cdr-cons (:e svar-p) (:e svex-alist-eval) (:e svar-fix))
        (theory 'minimal-theory))
   :do-not-induct t))))

(local
 (defthmd s14-the-decoder-agrees-with-the-full-original-operation-row
  (equal (svexlist-eval (m5d-vg-decoder) (s14-public-native-base rst rx prior))
         (s14-progress-decode (nth 2 (m5d-vg-cursor-view prior)) (nth 8 (m5d-vg-cursor-view prior))))
  :hints (("Goal"
    :in-theory (union-theories '(m5d-vg-decoder svexlist-eval-of-svexlist-subst
             s14-actual-input-bindings-for-the-fitted-operation-decoder s14-progress-decode)
        (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-operation-code-is-the-evaluated-first-term
  (implies (consp terms)
    (equal (svex-eval (car terms) env) (car (svexlist-eval terms env))))
  :hints (("Goal" :in-theory (enable svexlist-eval)))))

(local
 (defthmd s14-native-decoder-fits-an-operation-term
  (consp (m5d-vg-decoder))
  :hints (("Goal" :in-theory (union-theories '((:e m5d-vg-decoder) (:e consp)) (theory 'minimal-theory))))))

(local
 (defthmd s14-operation-field-preserves-equal-decoder-rows
  (implies (equal x y) (equal (car x) (car y)))))

(local
 (defthmd s14-generated-decoder-op-is-the-original-m1-code
  (implies (and (natp pc) (< pc 104) (natp ell) (< ell 5) (natp pos) (< pos 128))
    (equal (car (s14-progress-decode pc pos))
           (s14-op-code (acl2::m5d-clock-source-op pc ell pos) *s14-operation-order*)))
  :hints (("Goal"
   :use (m5d-live-fitted-decode-is-the-actual-cursor-block
         (:instance s14-operation-field-preserves-equal-decoder-rows
             (x (s14-progress-decode pc pos)) (y (m5d-model-decode-row pc ell pos))))
   :in-theory (union-theories '(m5d-model-decode-row acl2::m5d-clock-source-op
              acl2::m5d-within-block car-cons cdr-cons (:e nth) (:e car))
              (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-actual-active-op-decode-selects-the-original-m1-source-operation
 (let* ((env (s14-public-native-base rst rx prior)) (view (m5d-vg-cursor-view prior))
        (pc (nth 2 view)) (ell (nth 7 view)) (pos (nth 8 view)) (limit (nth 9 view)))
   (implies (acl2::m5d-hardware-coordinate-p pc ell pos limit)
     (equal (svex-eval (car (m5d-vg-decoder)) env)
            (s14-op-code (acl2::m5d-clock-source-op pc ell pos) *s14-operation-order*))))
 :hints (("Goal"
   :use ((:instance s14-generated-decoder-op-is-the-original-m1-code
        (pc (nth 2 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
        (pos (nth 8 (m5d-vg-cursor-view prior))))
         s14-the-decoder-agrees-with-the-full-original-operation-row
         s14-native-decoder-fits-an-operation-term
         (:instance s14-operation-code-is-the-evaluated-first-term
              (terms (m5d-vg-decoder)) (env (s14-public-native-base rst rx prior))))
   :in-theory (union-theories '(
           acl2::m5d-hardware-coordinate-p (:e len) (:e <) (:e natp)
           (:e car) (:e nth) car-cons cdr-cons)
         (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
