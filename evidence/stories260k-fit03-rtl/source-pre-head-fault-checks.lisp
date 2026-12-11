(in-package "SV")
(include-book "source-head-no-fault"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(assert-event
  (equal *s03-head-fault-dependencies*
         '("div_fault" "div_ready" "div_valid" "exp_fault" "exp_range" "exp_valid"
           "issue" "op" "root_fault" "root_ready" "root_valid" "store")))

(defund s03-pre-head-selected-engine-is-ready-p (op issue store df dr dv ef er ev rf rr rv)
  (and (unsigned-byte-p 4 op) (bitp issue) (bitp store)
       (implies (equal issue 1)
         (case op
           (2 (and (equal ef 0) (equal er 0) (equal ev 1)))
           (9 (equal dr 1))
           (11 (equal rr 1))
           (otherwise t)))
       (implies (equal store 1)
         (case op
           (9 (and (equal df 0) (equal dv 1)))
           (11 (and (equal rf 0) (equal rv 1)))
           (otherwise t)))))

(defund s03-defined-engine-check-contacts-p (df dr dv ef er ev rf rr rv)
  (and (bitp df) (bitp dr) (bitp dv) (bitp ef) (bitp er) (bitp ev)
       (bitp rf) (bitp rr) (bitp rv)))

(local (defund s03-fault-vector-check-p (op pins)
  (b* (((list df dr dv ef er ev issue rf rr rv store) pins))
    (implies (s03-pre-head-selected-engine-is-ready-p op issue store df dr dv ef er ev rf rr rv)
      (equal (svexlist-eval *s03-head-fault-equations*
               (pairlis$ *s03-head-fault-dependencies* (list df dr dv ef er ev issue op rf rr rv store)))
             '(0 0))))))

(local (defun s03-check-all-fault-contact-bits (remaining op reversed-pins)
  (if (zp remaining)
      (s03-fault-vector-check-p op (revappend reversed-pins nil))
    (and (s03-check-all-fault-contact-bits (1- remaining) op (cons 0 reversed-pins))
         (s03-check-all-fault-contact-bits (1- remaining) op (cons 1 reversed-pins))))))

(local (defun s03-check-all-fault-contact-opcodes (count)
  (if (zp count) t
    (and (s03-check-all-fault-contact-bits 11 (1- count) nil)
         (s03-check-all-fault-contact-opcodes (1- count))))))

(local (defthmd s03-the-finite-fault-table-passes
  (s03-check-all-fault-contact-opcodes 16)
  :hints (("Goal" :in-theory (union-theories '((:e s03-check-all-fault-contact-opcodes))
                                             (theory 'minimal-theory))))))

(local (defthmd s03-the-finite-fault-table-checks-each-opcode-within-bounds
  (implies (and (natp op) (< op (nfix count))
                (s03-check-all-fault-contact-opcodes count))
    (s03-check-all-fault-contact-bits 11 op nil))
  :hints (("Goal" :induct (s03-check-all-fault-contact-opcodes count)
           :in-theory (disable s03-check-all-fault-contact-bits
                               (s03-check-all-fault-contact-bits))))))

(local (defun s03-fault-contacts-are-bits-p (pins)
  (if (atom pins) (equal pins nil)
    (and (bitp (car pins)) (s03-fault-contacts-are-bits-p (cdr pins))))))

(local (defun s03-follow-fault-contact-bits (pins reversed-pins)
  (if (atom pins) reversed-pins
    (s03-follow-fault-contact-bits (cdr pins) (cons (car pins) reversed-pins)))))

(local (defthmd s03-a-checked-fault-vector-has-the-claimed-result
  (implies (and (s03-fault-contacts-are-bits-p pins)
                (s03-check-all-fault-contact-bits (len pins) op reversed-pins))
    (s03-fault-vector-check-p op (revappend reversed-pins pins)))
  :hints (("Goal" :induct (s03-follow-fault-contact-bits pins reversed-pins)
           :in-theory (enable bitp))
          ("Subgoal *1/2" :cases ((equal (car pins) 0))))))

(local (defthm s03-only-the-selected-unit-ready-and-response-contacts-affect-pre-head-faults
  (implies (and (s03-pre-head-selected-engine-is-ready-p op issue store df dr dv ef er ev rf rr rv)
                (s03-defined-engine-check-contacts-p df dr dv ef er ev rf rr rv))
    (equal (svexlist-eval *s03-head-fault-equations*
             (pairlis$ *s03-head-fault-dependencies* (list df dr dv ef er ev issue op rf rr rv store)))
           '(0 0)))
  :hints (("Goal"
           :use (s03-the-finite-fault-table-passes
                 (:instance s03-the-finite-fault-table-checks-each-opcode-within-bounds (count 16))
                 (:instance s03-a-checked-fault-vector-has-the-claimed-result
                            (pins (list df dr dv ef er ev issue rf rr rv store)) (reversed-pins nil)))
           :in-theory (e/d (s03-fault-vector-check-p s03-pre-head-selected-engine-is-ready-p
                           s03-defined-engine-check-contacts-p unsigned-byte-p integer-range-p)
                          (svexlist-eval pairlis$ s03-check-all-fault-contact-bits
                           s03-check-all-fault-contact-opcodes))
           :do-not-induct t))
  :rule-classes nil))

(defthm stories260k-fit03-the-measured-pre-head-engine-checks-are-quiet-with-the-selected-healthy-handshake
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (s03-pre-head-selected-engine-is-ready-p op issue store df dr dv ef er ev rf rr rv)
                  (s03-defined-engine-check-contacts-p df dr dv ef er ev rf rr rv)
                  (equal (s03-measured-paths *s03-head-fault-input-paths* pre)
                         (list df dr dv ef er ev issue op rf rr rv store)))
      (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))))
  :hints (("Goal"
           :use (s03-observed-core-fault-checks-use-the-measured-inputs
                 s03-only-the-selected-unit-ready-and-response-contacts-affect-pre-head-faults)
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
