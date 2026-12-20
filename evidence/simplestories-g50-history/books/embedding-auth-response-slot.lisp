(in-package "SV")

(include-book "embedding-auth-response-source"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defund fq468-auth-response-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-auth-response-source-edge-fsm-output-map))) (nth k outs)))

(defund fq468-auth-response-tag-clock (k envs outs)
  (let ((dispatch (fq468-auth-response-pin 'dispatch-seen k outs))
        (bank (fq468-auth-response-pin 'bank-seen k outs))
        (metadata (fq468-auth-response-pin 'metadata-seen k outs)))
    (and (fq468-clock (fq468-auth-response-source-edge-fsm-constraints) k envs outs)
         (unsigned-byte-p 1 dispatch)
         (unsigned-byte-p 5 (fq468-auth-response-pin 'write-seen k outs))
         (unsigned-byte-p 2 bank) (unsigned-byte-p 1 metadata)
         (equal (fq468-auth-response-pin 'rise-dispatch-seen (+ 1 k) outs) dispatch)
         (equal (fq468-auth-response-pin 'rise-bank-seen (+ 1 k) outs) bank)
         (equal (fq468-auth-response-pin 'rise-metadata-seen (+ 1 k) outs) metadata))))

(defund fq468-auth-response-tag-after-clock (slot k outs)
  (if (and (equal (fq468-auth-response-pin 'dispatch-seen k outs) 1)
           (equal (fq468-auth-response-pin 'write-seen k outs) slot))
      (logapp 2 (fq468-auth-response-pin 'bank-seen k outs)
                (fq468-auth-response-pin 'metadata-seen k outs))
    (fq468-auth-response-source-cell slot (fq468-auth-response-pin 'fifo-seen k outs))))

(defund fq468-auth-response-slot-correct (slot k envs initst hi lo)
  (let* ((outs (fq468-outputs envs initst))
         (expected (fq468-auth-response-tag-after-clock slot k outs)))
    (implies (and (fq468-auth-response-tag-clock k envs outs)
                  (unsigned-byte-p 96 hi) (unsigned-byte-p 96 lo)
                  (equal (fq468-auth-response-pin 'fifo-seen k outs) (4vec hi lo))
                  (integerp expected))
             (equal (fq468-auth-response-source-cell slot (fq468-auth-response-pin 'fifo-seen (+ 2 k) outs))
                    expected))))

(local (defthm fq468-auth-response-slot-phase-indices
  (implies (natp k)
           (and (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(local (defun fq468-auth-response-slot-theorem (prefix i)
  (intern-in-package-of-symbol (concatenate 'string prefix (str::natstr i)) 'fq468)))

(local (defun fq468-auth-response-slot-cases (count)
  (if (zp count)
      nil
    (cons `(equal slot ,(1- count)) (fq468-auth-response-slot-cases (1- count))))))

(local (defun fq468-auth-response-slot-events (count)
  (if (zp count)
      nil
    (let* ((slot (1- count))
           (name (fq468-auth-response-slot-theorem "FQ468-AUTH-PHYSICAL-TAG-SLOT-" slot))
           (edge (fq468-auth-response-slot-theorem "FQ468-G50-AUTH-RESPONSE-SOURCE-CELL-" slot)))
      (cons
       `(defthm ,name
          (fq468-auth-response-slot-correct ,slot k envs initst hi lo)
          :hints (("Goal"
                   :use (fq468-auth-response-slot-phase-indices
                         (:instance ,edge (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
                   :in-theory (e/d (fq468-auth-response-slot-correct fq468-auth-response-pin
                                    fq468-auth-response-tag-clock fq468-auth-response-tag-after-clock
                                    fq468-auth-response-source-cell fq468-outputs fq468-clock
                                    fq468-auth-response-source-edge-fsm-output-map)
                                   (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                                    lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                                    4vec 4vec-part-select logapp unsigned-byte-p))
                   :do-not-induct t)))
       (fq468-auth-response-slot-events slot))))))

(local (make-event (cons 'progn (fq468-auth-response-slot-events 32))))

(local (make-event
 `(fgl::def-fgl-thm fq468-auth-response-slot-cases-cover-the-ring
    :hyp (unsigned-byte-p 5 slot)
    :concl (or ,@(fq468-auth-response-slot-cases 32))
    :rule-classes nil)))

(make-event
 `(defthm fq468-g50-dispatch-writes-the-selected-response-tag-slot
    (implies (unsigned-byte-p 5 slot)
             (fq468-auth-response-slot-correct slot k envs initst hi lo))
    :hints (("Goal" :cases ,(fq468-auth-response-slot-cases 32)
             :use fq468-auth-response-slot-cases-cover-the-ring
             :do-not-induct t))
    :rule-classes nil))
