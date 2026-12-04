; The original program determines the ROM port, phase and template operand.
(in-package "SV")

(include-book "native-ordinary-fetch-clock-inputs" :dir :fit14-rom-context
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system
                     :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil))

(local
 (defun s14-rom-clock-template-check (bank pc)
   (let* ((ins (nth pc *s14-pc-insns*))
          (args (s14-fetch-operands-of-bank bank (cddr ins)))
          (arg (car args)))
     (and (implies (member-eq bank (s14-operand-fetch-banks-at-age pc 0))
            (and (consp arg) (eq (car arg) :rom)
                 (eq (s14-read-bank arg) bank)
                 (member-equal arg (cddr ins)) (not (member-eq (car ins) '(:embed :lut)))
                 (equal args (list arg))
                 (if (eq bank :weights)
                     (and (not (equal pc 1)) (member-equal pc *s14-weight-sites*))
                   (member-equal pc *s14-rotary-sites*))))
          (implies (member-eq bank (s14-operand-fetch-banks-at-age pc 1))
            (and (eq bank :weights) (equal pc 1) (eq (car ins) :embed)
                 (member-equal pc *s14-embed-sites*)))))))

(local
 (defun s14-rom-clock-program-check (n)
   (or (zp n)
       (and (s14-rom-clock-template-check :weights (1- n))
            (s14-rom-clock-template-check :rotary (1- n))
            (s14-rom-clock-program-check (1- n))))))

(local
 (defthmd s14-rom-clock-program-check-covers-a-selected-pc
   (implies (and (natp n) (natp pc) (< pc n) (s14-rom-clock-program-check n))
     (and (s14-rom-clock-template-check :weights pc)
          (s14-rom-clock-template-check :rotary pc)))
   :hints (("Goal"
     :induct (s14-rom-clock-program-check n)
     :in-theory (e/d (s14-rom-clock-program-check natp) (s14-rom-clock-template-check)))
    ("Subgoal *1/2" :cases ((equal pc (1- n)))))))

(defthmd s14-selected-rom-clock-follows-the-original-template-and-phase
  (let* ((ins (nth pc *s14-pc-insns*))
         (args (s14-fetch-operands-of-bank bank (cddr ins)))
         (arg (car args)))
    (implies (and (natp pc) (< pc 104)
                  (member-eq bank '(:weights :rotary))
                  (or (equal age 0) (equal age 1))
                  (member-eq bank (s14-operand-fetch-banks-at-age pc age)))
      (if (equal age 0)
          (and (consp arg) (eq (car arg) :rom)
               (eq (s14-read-bank arg) bank) (member-equal arg (cddr ins))
               (not (member-eq (car ins) '(:embed :lut))) (equal args (list arg))
               (if (eq bank :weights)
                   (and (not (equal pc 1)) (member-equal pc *s14-weight-sites*))
                 (member-equal pc *s14-rotary-sites*)))
        (and (eq bank :weights) (equal pc 1) (eq (car ins) :embed)
             (member-equal pc *s14-embed-sites*)))))
  :hints (("Goal"
    :use ((:instance s14-rom-clock-program-check-covers-a-selected-pc (n 104)))
    :in-theory (union-theories '(s14-rom-clock-template-check member-equal
          (:e s14-rom-clock-program-check) (:e equal) (:e natp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-rom-clock-evaluated-bit-or
   (implies (and (bitp (svex-eval a env)) (bitp (svex-eval b env)))
     (equal (svex-eval (svex-call 'bitor (list a b)) env)
            (if (or (equal (svex-eval a env) 1)
                    (equal (svex-eval b env) 1)) 1 0)))
   :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-bitor bitp)))))

(local
 (defthmd s14-rom-clock-guard-reads-the-selected-site
   (implies (integer-listp sites)
     (equal (svex-eval (s14-fetch-rotary-at-one-of-the-sites term sites) env)
            (if (member-equal (svex-eval term env) sites) 1 0)))
   :hints (("Goal"
     :induct (s14-fetch-rotary-at-one-of-the-sites term sites)
     :in-theory (union-theories '(s14-fetch-rotary-at-one-of-the-sites
           s14-rom-clock-evaluated-bit-or s14-event-routed-vg-equal s14-event-routed-eval-int
           integer-listp member-equal endp bitp (:e bitp) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))))))

(defthmd s14-reached-rom-phase-tests-the-actual-prior-pc-and-age
  (let* ((view (m5d-vg-cursor-view prior)) (pc (nth 2 view)) (age (nth 3 view)))
    (implies (and (natp pc) (< pc 104)
                  (member-eq bank '(:weights :rotary))
                  (or (equal age 0) (equal age 1))
                  (member-eq bank (s14-operand-fetch-banks-at-age pc age)))
      (s14-fetch-address-clock-selected-p bank prior rx)))
  :hints (("Goal"
    :use ((:instance s14-selected-rom-clock-follows-the-original-template-and-phase
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior))))
          (:instance m5d-vg-view-reads-the-actual-prior-registers (rst 1))
          (:instance s14-event-routed-old-field-of-environment
            (i 2) (env (s14-public-native-base 1 rx prior)))
          (:instance s14-event-routed-old-field-of-environment
            (i 3) (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(s14-fetch-address-clock-selected-p s14-fetch-rom-phase-guard
           m5d-vg-all s14-event-routed-vg-equal s14-event-routed-eval-int
           s14-reached-arithmetic-eval-and s14-rom-clock-evaluated-bit-or
           s14-rom-clock-guard-reads-the-selected-site s14-public-bit-difference-means-unequal
           member-equal (:e integer-listp) (:e bitp) (:e endp) (:e equal)
           (:e natp) (:e <) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-progress-and-nine-token-bits-supply-the-fitted-rom-address-domain
  (let* ((view (m5d-vg-cursor-view prior))
         (pc (nth 2 view)) (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view))
         (ell (nth 7 view)) (pos (nth 8 view)) (age (nth 3 view)) (limit (nth 9 view)))
    (implies (and (equal view (list 1 0 pc age i j k ell pos limit))
                  (s14-progress-domain view)
                  (unsigned-byte-p 9 (svex-eval (s14-fetch-original-physical-token-term)
                                                 (s14-public-native-base 1 rx prior))))
      (s14-fetch-clock-rom-address-domain prior rx)))
  :hints (("Goal"
    :use ((:instance s14-fitted-progress-domain-supplies-the-ordinary-scratch-address-domain
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-fetch-clock-rom-address-domain s14-scratch-operating-domain
           s14-in-address-domain nth (:e nth) (:e zp) (:e binary-+) (:e equal)
           (:e unsigned-byte-p) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
