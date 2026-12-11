(in-package "SV")
(include-book "source-sampled-sampler-related-pin"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-related-sampler-state-has-a-natural-edge
  (implies (s03-related-active-sampler-state-p prior edge ghost sampled cursor) (natp edge))
  :hints (("Goal"
           :in-theory (union-theories '(s03-related-active-sampler-state-p s03-active-sampler-command-history-state-p)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-synchronous-sampler-states-use-the-same-first-clock
  (equal (mv-nth 0 (s03-observe-sampled-source-edge prior pin edge ghost))
         (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration))))
  :hints (("Goal"
           :use ((:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx (pins pin))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (pins pin) (common (s260-source-configuration))))
           :in-theory (union-theories '(s03-trained-work-edge) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-nonempty-prefix-shorter-than-the-sampler-budget-leaves-a-preterminal-clock
  (implies (and (consp pins) (< (len pins) left))
    (and (< 1 left) (< (len (cdr pins)) (1- left))))
  :hints (("Goal" :in-theory (enable len) :do-not-induct t))))

(local (defthmd s03-sampler-countdown-combines-the-current-pin-with-the-tail-length
  (equal (+ (1- left) (- count))
         (+ left (- (1+ count))))
  :hints (("Goal" :do-not-induct t))))

(local (defthmd s03-a-typed-pin-history-has-a-typed-singleton-head
  (implies (and (consp pins) (acl2::tp-pins-p pins))
    (acl2::tp-pins-p (list (car pins))))
  :hints (("Goal" :in-theory (enable acl2::tp-pins-p) :do-not-induct t))))

; The observer and command history have separate ghosts. Advance both in
; the induction while leaving the two executable history functions intact.
(local (defun s03-sampler-prefix-induction (pins prior edge ghost sampled cursor)
  (if (endp pins) (list prior edge ghost sampled cursor)
    (b* ((pin (car pins))
         ((mv source & after-ghost) (s03-observe-sampled-source-edge prior pin edge ghost))
         ((mv after-reference & &) (acl2::ts-cycle pin edge acl2::*s14-trained-rom* sampled))
         ((mv & pre &) (s03-trained-work-edge prior pin))
         (after-cursor (s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                         (s03-reference-transmit-word (s03-transmit-command pre)))))
      (s03-sampler-prefix-induction (cdr pins) source (1+ edge) after-ghost after-reference after-cursor)))))

(defthmd stories260k-fit03-every-related-uncancelled-sampler-prefix-matches-all-observed-records-before-commit
  (b* ((rom acl2::*s14-trained-rom*)
       (left (s03-saved-local-sampler-clock-budget (s03-service-sampler-state prior)))
       ((list source after-edge after-ghost after-reference)
        (s03-source-and-reference-state-after-clocks pins prior edge ghost rom sampled))
       (after-cursor (nth 3 (s03-run-active-sampler-command-history pins prior edge rom sampled cursor))))
    (implies (and (acl2::tp-pins-p pins) (< (len pins) left)
                  (s03-related-active-sampler-state-p prior edge ghost sampled cursor)
                  (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom sampled))
      (and (s03-source-and-reference-clocks-agree-p pins prior edge ghost rom sampled)
           (s03-related-active-sampler-state-p source after-edge after-ghost after-reference after-cursor)
           (equal (s03-saved-local-sampler-clock-budget (s03-service-sampler-state source))
                  (- left (len pins))))))
  :hints (("Goal"
           :induct (s03-sampler-prefix-induction pins prior edge ghost sampled cursor)
           :in-theory (union-theories '(s03-sampler-prefix-induction (:induction s03-sampler-prefix-induction)
                                        s03-source-and-reference-clocks-agree-p s03-source-and-reference-state-after-clocks
                                        s03-run-active-sampler-command-history
                                        s03-the-synchronous-sampler-states-use-the-same-first-clock
                                        acl2::s03-reference-service-prefix-is-released-and-uncancelled-p
                                        acl2::tp-pins-p len natp nfix endp atom car-cons cdr-cons
                                        nth (:e nth) (:e len) (:e zp) (:e endp)
                                        (:e binary-+) (:e unary--) (:e equal)
                                        associativity-of-+ acl2::fold-consts-in-+ acl2::unicity-of-0)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :expand ((s03-source-and-reference-clocks-agree-p pins prior edge ghost acl2::*s14-trained-rom* sampled)
                    (s03-source-and-reference-state-after-clocks pins prior edge ghost acl2::*s14-trained-rom* sampled)
                    (s03-run-active-sampler-command-history pins prior edge acl2::*s14-trained-rom* sampled cursor))
           :use ((:instance stories260k-fit03-a-related-preterminal-sampler-pin-matches-its-record-and-preserves-the-full-relation
                            (pins (car pins)))
                 (:instance s03-a-nonempty-prefix-shorter-than-the-sampler-budget-leaves-a-preterminal-clock
                            (left (s03-saved-local-sampler-clock-budget (s03-service-sampler-state prior))))
                 (:instance s03-sampler-countdown-combines-the-current-pin-with-the-tail-length
                            (left (s03-saved-local-sampler-clock-budget (s03-service-sampler-state prior)))
                            (count (len (cdr pins))))
                 s03-a-typed-pin-history-has-a-typed-singleton-head
                 s03-a-related-sampler-state-has-a-natural-edge)
           :do-not-induct t)))
