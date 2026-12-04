; Extend the original cache-shadow execution by the next literal pin sample.
(in-package "ACL2")

(include-book "reference-cache-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)
(include-book "routed-service-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthmd m5d-literal-prefix-successor-edge-is-natural
   (implies (natp edge) (natp (1+ edge)))))

(local
 (defthmd m5d-literal-prefix-edge-is-unchanged-by-normalization
   (implies (natp edge)
     (and (equal (nfix edge) edge) (equal (+ 0 edge) edge)))))

(defthmd m5d-reference-shadow-prefix-appends-at-the-same-literal-clock
  (let ((reached (m5d-reference-cache-shadows-through history edge rom ref shadow dirty)))
    (implies (natp edge)
      (equal (m5d-reference-cache-shadows-through (append history suffix) edge rom ref shadow dirty)
             (m5d-reference-cache-shadows-through suffix (+ (len history) edge) rom
               (car reached) (cadr reached) (caddr reached)))))
  :hints (("Goal"
    :induct (m5d-reference-cache-shadows-through history edge rom ref shadow dirty)
    :in-theory (union-theories '(m5d-reference-cache-shadows-through binary-append len endp
          m5d-literal-prefix-edge-is-unchanged-by-normalization m5d-literal-prefix-successor-edge-is-natural
          associativity-of-+ commutativity-of-+ commutativity-2-of-+
          (:type-prescription len) (:e natp) (:e endp) (:e equal)
          mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory)))))

(defthmd m5d-reference-shadow-prefix-records-the-original-successor-on-the-next-pin
  (let ((reached (car (m5d-reference-cache-shadows-through past 1 rom (tp-reset) nil nil))))
    (equal (car (m5d-reference-cache-shadows-through
                  (append past (list pins)) 1 rom (tp-reset) nil nil))
           (m5ds-next pins (+ 1 (len past)) rom reached)))
  :hints (("Goal"
    :use ((:instance m5d-reference-shadow-prefix-appends-at-the-same-literal-clock
             (history past) (edge 1) (ref (tp-reset)) (shadow nil) (dirty nil)
             (suffix (list pins))))
    :in-theory (union-theories '(m5d-reference-cache-shadows-through m5ds-next
          commutativity-of-+ (:e natp) (:e endp) (:e equal)
          mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
