(in-package "SV")
(include-book "source-sampler-product-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-mass-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-product-next-words-fit-and-advance-before-the-last-bit
  (implies (and (unsigned-byte-p 40 work) (unsigned-byte-p 40 total)
                (unsigned-byte-p 64 draw) (unsigned-byte-p 6 index))
    (let ((value (s03-sampler-product-next work draw total index)))
      (and (unsigned-byte-p 40 (car value)) (unsigned-byte-p 64 (cadr value))
           (unsigned-byte-p 6 (caddr value))
           (if (< index 63) (and (equal (caddr value) (1+ index)) (equal (cadddr value) 7))
             (and (equal (caddr value) 0) (equal (cadddr value) 8))))))
  :rule-classes nil))

(local (defthmd s03-product-clock-next-state-is-still-ready-before-the-terminal-bit
  (let* ((next (s03-configured-local-product-clock saved))
         (index (nth 17 saved)))
    (implies (and (s03-saved-product-input-p saved) (< index 63))
      (and (s03-saved-product-input-p next) (equal (nth 17 next) (1+ index)))))
  :hints (("Goal"
           :use (stories260k-fit03-local-product-steps-simulate-the-numerical-accumulator
                 s03-product-physical-update-reads-the-selected-next-words
                 (:instance s03-product-next-words-fit-and-advance-before-the-last-bit
                            (work (nth 9 saved)) (total (nth 7 saved)) (draw (nth 16 saved)) (index (nth 17 saved)))
                 (:instance s03-local-sampler-clock-returns-the-complete-register-list
                            (inputs '(1 0 0 0 0 0 0)) (rom acl2::*s03-packed-sampling-image*))
                 (:instance stories260k-fit03-the-local-source-sampler-clock-restores-all-declared-four-state-widths
                            (inputs '(1 0 0 0 0 0 0)) (rom acl2::*s03-packed-sampling-image*)))
           :in-theory (union-theories '(s03-configured-local-product-clock s03-saved-product-input-p s03-product-registers
                                       car-cons cdr-cons cons-equal (:e equal))
                                      (theory 'minimal-theory))))))

(defun s03-run-local-product-clocks (count saved)
  (if (zp count) saved
    (s03-run-local-product-clocks (1- count) (s03-configured-local-product-clock saved))))

(local (defthmd s03-one-local-product-clock-restores-the-typed-registers
  (s03-typed-sampler-registers-p (s03-configured-local-product-clock saved))
  :hints (("Goal"
           :use ((:instance s03-source-and-local-sampler-clock-vectors-have-the-declared-four-state-widths
                            (inputs '(1 0 0 0 0 0 0)) (rom acl2::*s03-packed-sampling-image*)))
           :in-theory (union-theories '(s03-configured-local-product-clock) (theory 'minimal-theory))))))

(defthm s03-local-product-run-keeps-the-declared-widths
  (implies (or (not (zp count)) (s03-typed-sampler-registers-p saved))
    (s03-typed-sampler-registers-p (s03-run-local-product-clocks count saved)))
  :hints (("Goal" :induct (s03-run-local-product-clocks count saved)
           :in-theory (union-theories '(s03-run-local-product-clocks s03-one-local-product-clock-restores-the-typed-registers
                                       (:e binary-+) (:e <) (:t zp))
                                      (theory 'minimal-theory)))))

(local (defthmd s03-product-frame-register-positions
  (and (equal (nth 13 saved) (cadr (cddddr (cddddr (cddddr saved)))))
       (equal (nth 14 saved) (caddr (cddddr (cddddr (cddddr saved))))))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-product-clock-preserves-the-memory-and-generator
  (implies (s03-saved-product-input-p saved)
    (let ((next (s03-configured-local-product-clock saved)))
      (and (equal (car (cddddr next)) (car (cddddr saved)))
           (equal (nth 13 next) (nth 13 saved))
           (equal (nth 14 next) (nth 14 saved)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-live-sampler-clock-keeps-the-saved-values-of-unwritten-registers
                            (seed 0) (index 0) (score 0) (rom acl2::*s03-packed-sampling-image*)))
           :in-theory (union-theories '(s03-configured-local-product-clock s03-saved-product-input-p
                                       s03-select-sampler-field-expressions (:e s03-sampler-phase-retained-fields)
                                       (:e member-equal) member-equal car-cons cdr-cons cons-equal
                                       s03-product-frame-register-positions)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-product-clock-passes-readiness-to-the-positive-tail
  (implies (and (s03-saved-product-input-p saved) (not (zp count))
                (<= (+ count (nth 17 saved)) 64))
    (let ((next (s03-configured-local-product-clock saved)))
      (implies (not (zp (1- count)))
        (and (s03-saved-product-input-p next)
             (<= (+ (1- count) (nth 17 next)) 64)
             (equal (+ (1- count) (nth 17 next)) (+ count (nth 17 saved)))))))
  :hints (("Goal"
           :use (s03-product-clock-next-state-is-still-ready-before-the-terminal-bit)
           :in-theory (disable s03-saved-product-input-p s03-configured-local-product-clock)))))

(local (defthmd s03-product-clock-first-step-connects-to-the-reference-recurrence
  (implies (s03-saved-product-input-p saved)
    (let* ((next (s03-configured-local-product-clock saved))
           (regs (s03-product-registers saved))
           (result (s03-product-registers next)))
      (and (equal result (s03-sampler-product-next (car regs) (cadr regs) (nth 7 saved) (caddr regs)))
           (equal (nth 7 next) (nth 7 saved)))))
  :hints (("Goal"
           :use (stories260k-fit03-local-product-steps-simulate-the-numerical-accumulator)
           :in-theory (union-theories '(s03-product-registers car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-local-product-clock-prefix-matches-the-compiled-arithmetic-run
  (implies (or (zp count)
               (and (s03-saved-product-input-p saved)
                    (<= (+ count (nth 17 saved)) 64)))
    (let* ((end (s03-run-local-product-clocks count saved))
           (total (nth 7 saved)))
      (and (equal (s03-product-registers end)
                  (s03-sampler-product-run count (s03-product-registers saved) total))
           (equal (nth 7 end) total)
           (equal (car (cddddr end)) (car (cddddr saved)))
           (equal (nth 13 end) (nth 13 saved))
           (equal (nth 14 end) (nth 14 saved)))))
  :hints (("Goal" :induct (s03-run-local-product-clocks count saved)
           :in-theory (union-theories '(s03-run-local-product-clocks s03-sampler-product-run
                                       (:t zp) (:e <) (:e binary-+)
                                       acl2::zp-open (:meta acl2::cancel_plus-lessp-correct))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-product-clock-first-step-connects-to-the-reference-recurrence
                 s03-product-clock-passes-readiness-to-the-positive-tail
                 s03-product-clock-preserves-the-memory-and-generator)))
  :rule-classes nil)

(defthm stories260k-fit03-sixty-four-local-product-clocks-produce-the-reference-target
  (implies (and (s03-saved-product-input-p saved) (equal (nth 17 saved) 0) (equal (nth 9 saved) 0))
    (equal (nth 9 (s03-run-local-product-clocks 64 saved))
           (acl2::ts-target (nth 16 saved) (nth 7 saved))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-local-product-clock-prefix-matches-the-compiled-arithmetic-run
                            (count 64))
                 (:instance stories260k-fit03-sixty-four-source-product-clocks-compute-the-sampling-target
                            (draw (nth 16 saved)) (total (nth 7 saved))))
           :in-theory (union-theories '(s03-saved-product-input-p s03-product-registers car-cons cdr-cons
                                       (:e <) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(local (defthmd s03-final-single-product-clock-initializes-the-cdf-registers
  (let ((next (s03-configured-local-product-clock saved)))
    (implies (and (s03-saved-product-input-p saved) (equal (nth 17 saved) 63))
      (and (equal (car next) 8) (equal (nth 1 next) 0)
           (equal (nth 2 next) 0) (equal (nth 8 next) 0))))
  :hints (("Goal"
           :use (s03-product-physical-update-reads-the-selected-next-words)
           :in-theory (union-theories '(s03-product-registers car-cons cdr-cons cons-equal (:e equal))
                                      (theory 'minimal-theory))))))

(defund s03-product-run-reaches-the-last-bit-p (count saved)
  (and (s03-saved-product-input-p saved) (not (zp count)) (equal (+ count (nth 17 saved)) 64)))

(local (defthmd s03-product-termination-count-passes-to-the-rest-of-the-clocks
  (implies (s03-product-run-reaches-the-last-bit-p count saved)
    (let ((next (s03-configured-local-product-clock saved)))
      (if (zp (1- count))
          (and (equal (car next) 8) (equal (nth 1 next) 0)
               (equal (nth 2 next) 0) (equal (nth 8 next) 0))
        (s03-product-run-reaches-the-last-bit-p (1- count) next))))
  :hints (("Goal"
           :use (s03-product-clock-passes-readiness-to-the-positive-tail
                 s03-final-single-product-clock-initializes-the-cdf-registers)
           :in-theory (enable s03-product-run-reaches-the-last-bit-p)))))

(defthm stories260k-fit03-last-local-product-clock-initializes-the-cdf-registers
  (implies (s03-product-run-reaches-the-last-bit-p count saved)
    (let ((end (s03-run-local-product-clocks count saved)))
      (and (equal (car end) 8) (equal (nth 1 end) 0)
           (equal (nth 2 end) 0) (equal (nth 8 end) 0))))
  :hints (("Goal" :induct (s03-run-local-product-clocks count saved)
           :in-theory (union-theories '(s03-run-local-product-clocks (:t zp) (:e binary-+) (:e <))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2" :use (s03-product-termination-count-passes-to-the-rest-of-the-clocks))
          ("Subgoal *1/1" :in-theory (enable s03-product-run-reaches-the-last-bit-p)))
  :rule-classes nil)
