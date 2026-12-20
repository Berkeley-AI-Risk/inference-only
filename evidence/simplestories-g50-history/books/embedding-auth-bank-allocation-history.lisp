(in-package "SV")

(include-book "embedding-auth-bank-fill-state" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-bank-capture" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defund fq468-bank-tag-unassigned (phase)
  (or (equal phase 0) (equal phase 15)))

; The tag register has no reset. Require defined tag data only after a
; witnessed assignment, or when retaining an already defined tag.
(defund fq468-bank-allocation-step (map k outs)
  (let ((assign (fq468-auth-bank-pin map 'assign-seen k outs))
        (offer (fq468-auth-bank-pin map 'new-page-seen k outs))
        (page (fq468-auth-bank-pin map 'page-seen k outs))
        (next (fq468-auth-bank-pin map 'page-seen (+ 2 k) outs))
        (phase (fq468-auth-bank-pin map 'phase-seen k outs))
        (next-phase (fq468-auth-bank-pin map 'phase-seen (+ 2 k) outs)))
    (and (unsigned-byte-p 1 assign)
         (if (equal assign 1)
             (and (unsigned-byte-p 11 offer) (equal next offer))
           (and (implies (unsigned-byte-p 11 page) (equal next page))
                (implies (fq468-bank-tag-unassigned phase) (fq468-bank-tag-unassigned next-phase)))))))

(defun fq468-bank-allocation-transition-window (n map k outs)
  (if (zp n)
      t
    (and (fq468-bank-allocation-step map k outs)
         (fq468-bank-allocation-transition-window (1- n) map (+ 2 k) outs))))

; NIL means no assignment. Offset zero denotes an accepted assignment on the
; first clock. A prefetch may assign the bank before its eventual request.
(defun fq468-bank-last-allocation-offset (n map k outs)
  (if (zp n)
      nil
    (let ((later (fq468-bank-last-allocation-offset (1- n) map (+ 2 k) outs)))
      (if later
          (+ 1 later)
        (if (equal (fq468-auth-bank-pin map 'assign-seen k outs) 1) 0 nil)))))

(defthm fq468-bank-last-allocation-identifies-the-current-tag
  (let* ((offset (fq468-bank-last-allocation-offset n map k outs))
         (end (fq468-after-clocks n k))
         (end-page (fq468-auth-bank-pin map 'page-seen end outs)))
    (implies (fq468-bank-allocation-transition-window n map k outs)
             (if offset
                 (let* ((assign (fq468-after-clocks offset k))
                        (offer (fq468-auth-bank-pin map 'new-page-seen assign outs)))
                   (and (natp offset) (< offset n)
                        (equal (fq468-auth-bank-pin map 'assign-seen assign outs) 1)
                        (unsigned-byte-p 11 end-page)
                        (equal end-page offer)))
               (and (implies (unsigned-byte-p 11 (fq468-auth-bank-pin map 'page-seen k outs))
                             (equal end-page (fq468-auth-bank-pin map 'page-seen k outs)))
                    (implies (fq468-bank-tag-unassigned (fq468-auth-bank-pin map 'phase-seen k outs))
                             (fq468-bank-tag-unassigned (fq468-auth-bank-pin map 'phase-seen end outs)))))))
  :hints (("Goal"
           :induct (fq468-bank-last-allocation-offset n map k outs)
           :in-theory (e/d (fq468-bank-last-allocation-offset fq468-bank-allocation-transition-window
                            fq468-bank-allocation-step fq468-after-clocks)
                           (fq468-auth-bank-pin fq468-bank-tag-unassigned unsigned-byte-p))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(defthm fq468-ready-bank-has-a-last-allocation-with-its-current-page
  (let* ((offset (fq468-bank-last-allocation-offset n map k outs))
         (end (fq468-after-clocks n k))
         (assign (fq468-after-clocks offset k)))
    (implies (and (fq468-bank-allocation-transition-window n map k outs)
                  (equal (fq468-auth-bank-pin map 'phase-seen k outs) 0)
                  (equal (fq468-auth-bank-pin map 'phase-seen end outs) 9))
             (and (natp offset) (< offset n)
                  (equal (fq468-auth-bank-pin map 'assign-seen assign outs) 1)
                  (unsigned-byte-p 11 (fq468-auth-bank-pin map 'page-seen end outs))
                  (equal (fq468-auth-bank-pin map 'new-page-seen assign outs)
                         (fq468-auth-bank-pin map 'page-seen end outs)))))
  :hints (("Goal"
           :use fq468-bank-last-allocation-identifies-the-current-tag
           :in-theory (e/d (fq468-bank-tag-unassigned)
                           (fq468-bank-allocation-transition-window fq468-bank-last-allocation-offset
                            fq468-auth-bank-pin fq468-after-clocks unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-bank-qualified-allocation-clock (map constraints k envs outs)
  (let ((rise (+ 1 k))
        (assign (fq468-auth-bank-pin map 'assign-seen k outs)))
    (and (fq468-clock constraints k envs outs)
         (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) 1)
         (unsigned-byte-p 1 assign)
         (equal (fq468-auth-bank-pin map 'rise-assign-seen rise outs) assign)
         (equal (fq468-auth-bank-pin map 'rise-phase-seen rise outs) (fq468-auth-bank-pin map 'phase-seen k outs))
         (equal (fq468-auth-bank-pin map 'rise-page-seen rise outs) (fq468-auth-bank-pin map 'page-seen k outs))
         (unsigned-byte-p 1 (fq468-auth-bank-pin map 'fault-seen k outs))
         (unsigned-byte-p 1 (fq468-auth-bank-pin map 'protocol-seen k outs))
         (unsigned-byte-p 1 (fq468-auth-bank-pin map 'digest-error-seen k outs))
         (implies (equal assign 1)
                  (and (unsigned-byte-p 11 (fq468-auth-bank-pin map 'new-page-seen k outs))
                       (equal (fq468-auth-bank-pin map 'rise-new-page-seen rise outs)
                              (fq468-auth-bank-pin map 'new-page-seen k outs)))))))

(defun fq468-bank-qualified-allocation-window (n map constraints k envs outs)
  (if (zp n)
      t
    (and (fq468-bank-qualified-allocation-clock map constraints k envs outs)
         (fq468-bank-qualified-allocation-window (1- n) map constraints (+ 2 k) envs outs))))

(local (defthm fq468-bank-allocation-view-clock-indices
  (implies (natp k)
           (and (integerp (+ 1 k)) (<= 1 (+ 1 k)) (equal (+ -1 (+ 1 k)) k)
                (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(defmacro fq468-prove-bank-allocation-history (bank)
  (let* ((suffix (str::natstr bank))
         (path (concatenate 'string "u_machine.u_auth.g_bank[" suffix "].u_bank."))
         (name (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-ALLOCATION-" suffix) 'fq468))
         (data (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-ALLOCATION-DATA-" suffix) 'fq468))
         (spec (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-ALLOCATION-SPEC-" suffix) 'fq468))
         (map (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-ALLOCATION-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (constraints (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-ALLOCATION-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (write-algebra (intern-in-package-of-symbol (concatenate 'string "FQ468-BANK-TAG-WRITE-ALGEBRA-" suffix) 'fq468))
         (hold-algebra (intern-in-package-of-symbol (concatenate 'string "FQ468-BANK-TAG-HOLD-ALGEBRA-" suffix) 'fq468))
         (unassigned-algebra (intern-in-package-of-symbol (concatenate 'string "FQ468-BANK-UNASSIGNED-ALGEBRA-" suffix) 'fq468))
         (write-edge (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-ALLOCATION-CAPTURES-ITS-PAGE-" suffix) 'fq468))
         (hold-edge (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-KEEPS-THE-TAG-WITHOUT-ALLOCATION-" suffix) 'fq468))
         (unassigned-edge (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-UNASSIGNED-BANK-NEEDS-AN-ALLOCATION-" suffix) 'fq468))
         (aliases (intern-in-package-of-symbol (concatenate 'string "FQ468-BANK-ALLOCATION-OBSERVERS-AGREE-" suffix) 'fq468))
         (step (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-CLOCK-FOLLOWS-THE-ALLOCATION-STEP-" suffix) 'fq468))
         (history (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-ALLOCATION-CLOCKS-FOLLOW-THE-TAG-HISTORY-" suffix) 'fq468))
         (select (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-READY-BANK-SELECTS-THE-ALLOCATION-OF-ITS-PAGE-" suffix) 'fq468)))
    `(progn
       (defsvtv$ ,name :design *g50-board-design*
        :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
        :stages
        ((:label low
          :inputs (("core_clk_i" 0) ("reset_n_i" reset :hold t))
          :overrides
          ((,(concatenate 'string path "begin_fire") assign :cond assign-test :output assign-seen)
           (,(concatenate 'string path "page_o") page :cond page-test :output page-seen)
           (,(concatenate 'string path "begin_page_i") new-page :cond new-page-test :output new-page-seen)
           (,(concatenate 'string path "state_q") phase :cond phase-test :output phase-seen)
           (,(concatenate 'string path "fault_o") fault :cond fault-test :output fault-seen)
           (,(concatenate 'string path "protocol_error") protocol :cond protocol-test :output protocol-seen)
           (,(concatenate 'string path "digest_error") digest-error :cond digest-error-test :output digest-error-seen)))
         (:label rise
          :inputs (("core_clk_i" 1))
          :outputs ((,(concatenate 'string path "begin_fire") rise-assign-seen)
                    (,(concatenate 'string path "page_o") rise-page-seen)
                    (,(concatenate 'string path "begin_page_i") rise-new-page-seen)
                    (,(concatenate 'string path "state_q") rise-phase-seen)))
         (:label after
          :inputs (("core_clk_i" 0))
          :outputs ((,(concatenate 'string path "page_o") next-page)
                    (,(concatenate 'string path "state_q") next-phase)))))
       (def-svtv-data-export ,data)
       (make-event '(def-svtv-refinement ,name ,data :svtv-spec ,spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
       (make-event
        '(def-svtv-generalized-thm ,write-algebra
          :svtv ,name :svtv-spec ,spec :input-vars () :input-var-bindings ((reset 1)) :spec-override-vars ()
          :override-vars (new-page) :override-var-bindings ((assign 1))
          :unsigned-byte-hyps t :output-vars (next-page)
          :concl (equal next-page new-page)))
       (make-event '(def-svtv-to-fsm-thm ,write-edge
                     :svtv-spec-thmname ,write-algebra :eliminate-override-vars :all :rule-classes nil))
       (make-event
        '(def-svtv-generalized-thm ,hold-algebra
          :svtv ,name :svtv-spec ,spec :input-vars () :input-var-bindings ((reset 1)) :spec-override-vars ()
          :override-vars (page) :override-var-bindings ((assign 0))
          :unsigned-byte-hyps t :output-vars (next-page)
          :concl (equal next-page page)))
       (make-event '(def-svtv-to-fsm-thm ,hold-edge
                     :svtv-spec-thmname ,hold-algebra :eliminate-override-vars :all :rule-classes nil))
       (make-event
        '(def-svtv-generalized-thm ,unassigned-algebra
          :svtv ,name :svtv-spec ,spec :input-vars () :input-var-bindings ((reset 1)) :spec-override-vars ()
          :override-vars (phase fault protocol digest-error) :override-var-bindings ((assign 0))
          :unsigned-byte-hyps t :output-vars (next-phase)
          :hyp (or (equal phase 0) (equal phase 15))
          :concl (or (equal next-phase 0) (equal next-phase 15))))
       (make-event '(def-svtv-to-fsm-thm ,unassigned-edge
                     :svtv-spec-thmname ,unassigned-algebra :eliminate-override-vars :all :rule-classes nil))
       (local (defthm ,aliases
         (and (equal (cadr (hons-get 'next-page (,map))) (cadr (hons-get 'page-seen (,map))))
              (equal (cadr (hons-get 'next-phase (,map))) (cadr (hons-get 'phase-seen (,map)))))
         :hints (("Goal" :in-theory (enable ,map)))
         :rule-classes nil))
       (defthm ,step
         (let ((outs (fq468-outputs envs initst)))
           (implies (fq468-bank-qualified-allocation-clock (,map) (,constraints) k envs outs)
                    (fq468-bank-allocation-step (,map) k outs)))
         :hints (("Goal"
                  :use (fq468-bank-allocation-view-clock-indices ,aliases
                        (:instance ,write-edge (base-cycle k) (base-cycle+2 (+ 2 k)))
                        (:instance ,hold-edge (base-cycle k) (base-cycle+2 (+ 2 k)))
                        (:instance ,unassigned-edge (base-cycle k) (base-cycle+2 (+ 2 k))))
                  :in-theory (e/d (fq468-bank-qualified-allocation-clock fq468-bank-allocation-step fq468-bank-tag-unassigned
                                   fq468-clock fq468-outputs fq468-auth-bank-pin ,map unsigned-byte-p integer-range-p)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                                   lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
                  :do-not-induct t))
         :rule-classes nil)
       (defthm ,history
         (let ((outs (fq468-outputs envs initst)))
           (implies (fq468-bank-qualified-allocation-window n (,map) (,constraints) k envs outs)
                    (fq468-bank-allocation-transition-window n (,map) k outs)))
         :hints (("Goal"
                  :induct (fq468-bank-qualified-allocation-window n (,map) (,constraints) k envs (fq468-outputs envs initst))
                  :in-theory (e/d (fq468-bank-qualified-allocation-window fq468-bank-allocation-transition-window)
                                  (fq468-outputs fq468-bank-qualified-allocation-clock fq468-bank-allocation-step ,map ,constraints))
                  :do-not '(generalize eliminate-destructors))
                 ("Subgoal *1/2" :use ,step :do-not-induct t))
         :rule-classes nil)
       (defthm ,select
         (let* ((outs (fq468-outputs envs initst))
                (offset (fq468-bank-last-allocation-offset n (,map) k outs))
                (end (fq468-after-clocks n k))
                (assign (fq468-after-clocks offset k)))
           (implies (and (fq468-bank-qualified-allocation-window n (,map) (,constraints) k envs outs)
                         (equal (fq468-auth-bank-pin (,map) 'phase-seen k outs) 0)
                         (equal (fq468-auth-bank-pin (,map) 'phase-seen end outs) 9))
                    (and (natp offset) (< offset n)
                         (equal (fq468-auth-bank-pin (,map) 'assign-seen assign outs) 1)
                         (unsigned-byte-p 11 (fq468-auth-bank-pin (,map) 'page-seen end outs))
                         (equal (fq468-auth-bank-pin (,map) 'new-page-seen assign outs)
                                (fq468-auth-bank-pin (,map) 'page-seen end outs)))))
         :hints (("Goal"
                  :use (,history (:instance fq468-ready-bank-has-a-last-allocation-with-its-current-page
                                    (map (,map)) (outs (fq468-outputs envs initst))))
                  :in-theory (disable fq468-outputs fq468-bank-qualified-allocation-window fq468-bank-allocation-transition-window
                                      fq468-bank-last-allocation-offset fq468-after-clocks fq468-auth-bank-pin unsigned-byte-p ,map ,constraints)
                  :do-not-induct t))
         :rule-classes nil))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-prove-bank-allocation-history 0)
 (fq468-prove-bank-allocation-history 1)
 (fq468-prove-bank-allocation-history 2)
 (fq468-prove-bank-allocation-history 3))
