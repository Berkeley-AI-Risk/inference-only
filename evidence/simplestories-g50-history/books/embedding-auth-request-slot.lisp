(in-package "SV")

(include-book "embedding-auth-request-write"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defund fq468-auth-request-write-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-auth-request-write-fsm-output-map))) (nth k outs)))

(defund fq468-auth-request-slot-clock (k envs outs)
  (and (fq468-clock (fq468-auth-request-write-fsm-constraints) k envs outs)
       (unsigned-byte-p 1 (fq468-auth-request-write-pin 'lock-seen k outs))
       (unsigned-byte-p 1 (fq468-auth-request-write-pin 'fault-seen k outs))
       (unsigned-byte-p 1 (fq468-auth-request-write-pin 'valid-seen k outs))
       (unsigned-byte-p 7 (fq468-auth-request-write-pin 'count-seen k outs))
       (unsigned-byte-p 6 (fq468-auth-request-write-pin 'pointer-seen k outs))
       (unsigned-byte-p 19 (fq468-auth-request-write-pin 'address-seen k outs))))

(defund fq468-auth-request-cell-after-clock (slot k outs)
  (if (and (equal (fq468-auth-request-write-pin 'lock-seen k outs) 1)
           (equal (fq468-auth-request-write-pin 'fault-seen k outs) 0)
           (< (fq468-auth-request-write-pin 'count-seen k outs) 64)
           (equal (fq468-auth-request-write-pin 'valid-seen k outs) 1)
           (equal (fq468-auth-request-write-pin 'pointer-seen k outs) slot))
      (loghead 18 (fq468-auth-request-write-pin 'address-seen k outs))
    (fq468-auth-request-cell slot (fq468-auth-request-write-pin 'fifo-seen k outs))))

(defund fq468-auth-request-slot-correct (slot k envs initst hi lo)
  (let* ((outs (fq468-outputs envs initst))
         (expected (fq468-auth-request-cell-after-clock slot k outs)))
    (implies (and (fq468-auth-request-slot-clock k envs outs)
                  (unsigned-byte-p 1152 hi) (unsigned-byte-p 1152 lo)
                  (equal (fq468-auth-request-write-pin 'fifo-seen k outs) (4vec hi lo))
                  (integerp expected))
             (equal (fq468-auth-request-cell slot (fq468-auth-request-write-pin 'fifo-seen (+ 2 k) outs))
                    expected))))

(local (defthm fq468-auth-request-slot-phase-indices
  (implies (natp k)
           (and (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(local (defun fq468-auth-request-slot-cases (count)
  (if (zp count)
      nil
    (cons `(equal slot ,(1- count)) (fq468-auth-request-slot-cases (1- count))))))

(local (defun fq468-auth-request-slot-events (count)
  (if (zp count)
      nil
    (let* ((slot (1- count))
           (suffix (str::natstr slot))
           (name (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-PHYSICAL-REQUEST-SLOT-" suffix) 'fq468))
           (edge (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-AUTH-REQUEST-FIFO-CELL-" suffix) 'fq468)))
      (cons
       `(defthm ,name
          (fq468-auth-request-slot-correct ,slot k envs initst hi lo)
          :hints (("Goal"
                   :use (fq468-auth-request-slot-phase-indices
                         (:instance ,edge (base-cycle k) (base-cycle+2 (+ 2 k))))
                   :in-theory (e/d (fq468-auth-request-slot-correct fq468-auth-request-write-pin
                                    fq468-auth-request-slot-clock fq468-auth-request-cell-after-clock
                                    fq468-auth-request-cell fq468-outputs fq468-clock
                                    fq468-auth-request-write-fsm-output-map)
                                   (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                                    lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                                    4vec 4vec-part-select loghead unsigned-byte-p))
                   :do-not-induct t)))
       (fq468-auth-request-slot-events slot))))))

(local (make-event (cons 'progn (fq468-auth-request-slot-events 64))))

(local (make-event
 `(fgl::def-fgl-thm fq468-auth-request-slot-cases-cover-the-ring
    :hyp (unsigned-byte-p 6 slot)
    :concl (or ,@(fq468-auth-request-slot-cases 64))
    :rule-classes nil)))

(make-event
 `(defthm fq468-g50-admission-writes-the-selected-request-address-slot
    (implies (unsigned-byte-p 6 slot)
             (fq468-auth-request-slot-correct slot k envs initst hi lo))
    :hints (("Goal" :cases ,(fq468-auth-request-slot-cases 64)
             :use fq468-auth-request-slot-cases-cover-the-ring
             :do-not-induct t))
    :rule-classes nil))
