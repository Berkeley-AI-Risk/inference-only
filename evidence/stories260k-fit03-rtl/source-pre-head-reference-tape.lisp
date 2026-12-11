(in-package "SV")
(include-book "source-pre-head-tape-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-reference-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defun s03-follow-the-active-physical-and-reference-tape-prefix
    (pins prior common rom sampled greedy shadow dirty)
  (if (endp pins) (list prior sampled greedy shadow dirty)
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common))
         ((mv sampled-next & &) (acl2::ts-core-clock rom sampled))
         ((mv greedy-next & &) (acl2::tp-engine rom greedy))
         ((list shadow-next dirty-next) (acl2::m5d-cache-shadow-step rom greedy shadow dirty)))
      (s03-follow-the-active-physical-and-reference-tape-prefix
       (cdr pins) next common rom sampled-next greedy-next shadow-next dirty-next)))))

(local (defthmd s03-a-single-quiet-pre-head-source-pin-supplies-the-next-reference-alignment
  (b* ((next (mv-nth 0 (s03-configured-source-edge prior (car pins) common)))
       ((mv sampled-next & &) (acl2::ts-core-clock rom sampled))
       ((mv greedy-next & &) (acl2::tp-engine rom greedy))
       ((list shadow-next dirty-next) (acl2::m5d-cache-shadow-step rom greedy shadow dirty)))
    (implies (and (consp pins) (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (len tail) 2) (s03-released-quiet-pre-head-prefix-p pins prior common))
      (s03-sampled-source-cursor-aligned-p next rom sampled-next greedy-next tail shadow-next dirty-next)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-exact-source-and-sampled-reference-remain-aligned-through-any-released-quiet-pre-head-prefix
                            (pins (list (car pins))))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins (car pins))))
           :expand ((s03-released-quiet-pre-head-prefix-p pins prior common))
           :in-theory (set-difference-theories
                        (union-theories '(s03-released-quiet-pre-head-prefix-p s03-service-state-after-pins
                                          s03-sampled-reference-after-released-core-clocks acl2::len-of-cons
                                          car-cons cdr-cons endp (:e len) (:e equal) (:e zp) (:e binary-+))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))))

(local (defthmd s03-reference-alignment-entails-the-active-physical-cursor-domain
  (implies (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
    (s14-progress-domain (s03-pre-head-saved-cursor prior)))
  :hints (("Goal" :in-theory (union-theories '(s03-sampled-source-cursor-aligned-p) (theory 'minimal-theory))))))

(defthm stories260k-fit03-a-released-quiet-reference-aligned-prefix-has-active-physical-core-clocks
  (implies (and (acl2::tp-pins-p pins) (equal (len tail) 2)
                (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                (s03-released-quiet-pre-head-prefix-p pins prior common))
    (and (s03-before-head-each-core-clock-is-busy-p pins prior common)
         (s03-released-uncancelled-core-pin-prefix-p pins prior common)))
  :hints (("Goal" :induct (s03-follow-the-active-physical-and-reference-tape-prefix
                          pins prior common rom sampled greedy shadow dirty)
           :in-theory (union-theories '(s03-before-head-each-core-clock-is-busy-p
                                        s03-released-uncancelled-core-pin-prefix-p s03-released-quiet-pre-head-prefix-p
                                        (:induction s03-follow-the-active-physical-and-reference-tape-prefix)
                                        acl2::tp-pins-p endp car-cons cdr-cons)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-a-single-quiet-pre-head-source-pin-supplies-the-next-reference-alignment
                 s03-reference-alignment-entails-the-active-physical-cursor-domain
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins (car pins)))
                 (:instance stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin (pins (car pins))))))
  :rule-classes nil)

(defthm stories260k-fit03-a-binary-released-quiet-reference-aligned-pre-head-prefix-preserves-the-matching-tape-and-the-idle-generator
  (let* ((common (s260-source-configuration))
         (after (s03-service-state-after-pins pins prior common))
         (sampler (s03-service-sampler-state prior))
         (tape (acl2::tp-get :tape sampled)))
    (implies (and (acl2::tp-pins-p pins) (equal (len tail) 2) (<= (len tape) 128)
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (s03-released-quiet-pre-head-prefix-p pins prior common)
                  (s03-typed-sampler-registers-p sampler) (equal (car sampler) 0)
                  (s03-saved-tape-matches-logical-tape-p tape prior))
      (and (equal (s03-service-sampler-state after) sampler)
           (s03-saved-tape-matches-logical-tape-p tape after))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-released-quiet-reference-aligned-prefix-has-active-physical-core-clocks
                            (common (s260-source-configuration)))
                 (:instance stories260k-fit03-any-released-uncancelled-history-of-active-pre-head-clocks-preserves-the-idle-sampler-and-seed
                            (common (s260-source-configuration)))
                 (:instance stories260k-fit03-a-binary-released-pre-head-history-keeps-the-logical-tape-in-the-physical-tape-ram
                            (tape (acl2::tp-get :tape sampled))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
