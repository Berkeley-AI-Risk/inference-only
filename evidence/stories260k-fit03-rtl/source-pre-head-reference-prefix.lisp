(in-package "SV")
(include-book "source-pre-head-reference-plan-live"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-result-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-pre-head-work-clock-saves-the-configured-source-successor
  (equal (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common)))
         (mv-nth 0 (s03-configured-source-edge prior pins common)))
  :hints (("Goal" :in-theory (enable s03-work-edge s03-configured-source-edge)))))

(defun s03-released-quiet-pre-head-prefix-p (pins prior common)
  (if (endp pins) t
    (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior (car pins) common))))
      (and (< (nth 2 (s03-pre-head-saved-cursor prior)) 98)
           (equal (s03-head-contact "rst_n" pre) 1)
           (equal (s03-head-contact "cancel" pre) 0)
           (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
           (s03-released-quiet-pre-head-prefix-p (cdr pins) next common)))))

(defun s03-sampled-reference-after-released-core-clocks (count rom sampled greedy shadow dirty)
  (if (zp count) (list sampled greedy shadow dirty)
    (b* (((mv sampled-next & &) (acl2::ts-core-clock rom sampled))
         ((mv greedy-next & &) (acl2::tp-engine rom greedy))
         ((list shadow-next dirty-next) (acl2::m5d-cache-shadow-step rom greedy shadow dirty)))
      (s03-sampled-reference-after-released-core-clocks (1- count) rom sampled-next greedy-next shadow-next dirty-next))))

(local (defun s03-follow-the-physical-and-reference-prefix (pins prior common rom sampled greedy shadow dirty)
  (if (endp pins) (list prior sampled greedy shadow dirty)
    (b* (((mv next & &) (s03-work-edge (s03-source-edge-environment prior (car pins) common)))
         ((mv sampled-next & &) (acl2::ts-core-clock rom sampled))
         ((mv greedy-next & &) (acl2::tp-engine rom greedy))
         ((list shadow-next dirty-next) (acl2::m5d-cache-shadow-step rom greedy shadow dirty)))
      (s03-follow-the-physical-and-reference-prefix (cdr pins) next common rom sampled-next greedy-next
                                                   shadow-next dirty-next)))))

(local (defthmd s03-a-released-quiet-pre-head-edge-advances-the-alignment-without-a-separate-plan-hypothesis
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((mv sampled-next & &) (acl2::ts-core-clock rom sampled))
       ((mv greedy-next & &) (acl2::tp-engine rom greedy))
       ((list shadow-next dirty-next) (acl2::m5d-cache-shadow-step rom greedy shadow dirty)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (len tail) 2) (< (nth 2 (s03-pre-head-saved-cursor prior)) 98)
                  (equal (s03-head-contact "rst_n" pre) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0)))
      (s03-sampled-source-cursor-aligned-p next rom sampled-next greedy-next tail shadow-next dirty-next)))
  :hints (("Goal"
           :use (stories260k-fit03-an-aligned-pre-head-source-cursor-has-an-active-sampled-reference-transaction
                 (:instance stories260k-fit03-the-physical-pre-head-cursor-and-the-sampled-reference-advance-together
                            (pins pin)))
           :in-theory (theory 'minimal-theory)))))

(local (defthmd s03-the-successor-of-a-pin-list-length-is-positive-and-decrements-back-to-that-length
  (and (integerp (len pins))
       (not (zp (1+ (len pins))))
       (equal (1- (1+ (len pins))) (len pins)))
  :hints (("Goal" :in-theory (enable len)))))

(defthm stories260k-fit03-the-exact-source-and-sampled-reference-remain-aligned-through-any-released-quiet-pre-head-prefix
  (b* ((after (s03-service-state-after-pins pins prior common))
       ((list sampled-next greedy-next shadow-next dirty-next)
        (s03-sampled-reference-after-released-core-clocks (len pins) rom sampled greedy shadow dirty)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (len tail) 2) (s03-released-quiet-pre-head-prefix-p pins prior common))
      (s03-sampled-source-cursor-aligned-p after rom sampled-next greedy-next tail shadow-next dirty-next)))
  :hints (("Goal" :induct (s03-follow-the-physical-and-reference-prefix pins prior common rom sampled greedy shadow dirty)
           :in-theory (union-theories '(s03-service-state-after-pins s03-sampled-reference-after-released-core-clocks
                                        (:induction s03-follow-the-physical-and-reference-prefix)
                                        s03-released-quiet-pre-head-prefix-p s03-the-pre-head-work-clock-saves-the-configured-source-successor
                                        s03-the-successor-of-a-pin-list-length-is-positive-and-decrements-back-to-that-length
                                        len endp (:e zp) (:e binary-+) acl2::unicity-of-0 acl2::fix
                                        acl2::fold-consts-in-+ associativity-of-+ commutativity-of-+
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2" :use ((:instance s03-a-released-quiet-pre-head-edge-advances-the-alignment-without-a-separate-plan-hypothesis
                                          (pin (car pins))))))
  :rule-classes nil)
