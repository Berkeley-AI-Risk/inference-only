(in-package "SV")
(include-book "source-sampled-head-mac-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-next-interruption"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(local (defthmd s03-a-bounded-prefix-of-binary-pins-is-also-binary
  (implies (and (acl2::tp-pins-p pins) (natp count) (<= count (len pins)))
    (acl2::tp-pins-p (take count pins)))
  :hints (("Goal" :induct (take count pins)
           :in-theory (enable acl2::tp-pins-p take len zp natp)))))

(local (defun s03-suffix-pin-induction (count pins)
  (declare (xargs :measure (nfix count)))
  (if (or (zp count) (endp pins)) pins
    (s03-suffix-pin-induction (1- count) (cdr pins)))))

(local (defthmd s03-a-suffix-of-a-binary-source-history-is-binary
  (implies (acl2::tp-pins-p pins)
    (acl2::tp-pins-p (nthcdr count pins)))
  :hints (("Goal" :induct (s03-suffix-pin-induction count pins)
           :in-theory (union-theories '(s03-suffix-pin-induction (:induction s03-suffix-pin-induction)
                                        acl2::tp-pins-p acl2::nthcdr-when-zp acl2::nthcdr-when-atom
                                        endp car-cons cdr-cons acl2::commutativity-of-+ (:e equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2" :expand ((nthcdr count pins))))))

(local (defthmd s03-the-first-pin-of-a-nonempty-binary-suffix-has-a-binary-reset-input
  (implies (and (acl2::tp-pins-p pins) (consp (nthcdr count pins)))
    (bitp (caar (nthcdr count pins))))
  :hints (("Goal" :use s03-a-suffix-of-a-binary-source-history-is-binary
           :expand ((acl2::tp-pins-p (nthcdr count pins)))
           :in-theory (union-theories '(car-cons cdr-cons) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-related-source-mac-budget-is-a-natural-clock-count
  (implies (s03-related-mac-clock-state-p prior pos ghost reference cursor)
    (natp (s03-head-clocks-left (s03-head-saved-cursor prior))))
  :hints (("Goal"
           :in-theory (e/d (s03-related-mac-clock-state-p s03-related-live-head-observer-state-p
                            s03-synchronized-head-clocks-p s03-head-live-cursor-p s03-head-clocks-left
                            unsigned-byte-p integer-range-p natp)
                           (s03-head-saved-cursor acl2::tp-get))
           :do-not-induct t))))

(defthmd stories260k-fit03-the-released-part-of-an-arbitrary-mac-input-history-matches-through-the-interruption-boundary
  (b* ((rom (acl2::stories260k-fixed-rom))
       (left (s03-head-clocks-left (s03-head-saved-cursor prior)))
       (count (acl2::s03-reference-released-prefix-length pins edge rom reference left))
       (prefix (take count pins))
       (suffix (nthcdr count pins))
       ((list after after-edge after-ghost after-reference)
        (s03-source-and-reference-state-after-clocks prefix prior edge ghost rom reference))
       (after-cursor (cadddr (s03-run-active-sampler-command-history prefix prior edge rom reference cursor))))
    (implies (and (natp edge) (acl2::tp-pins-p pins)
                  (s03-related-mac-clock-state-p prior pos ghost reference cursor))
      (and (acl2::ts-matches prefix (s03-observed-sampled-source-trace prefix prior edge ghost) edge rom reference)
           (equal after-edge (+ edge count))
           (equal (s03-head-clocks-left (s03-head-saved-cursor after)) (- left count))
           (implies (and (< count left) (< count (len pins)))
             (and (s03-related-mac-clock-state-p after pos after-ghost after-reference after-cursor)
                  (consp suffix) (acl2::tp-pins-p suffix)
                  (or (equal (caar suffix) 0) (acl2::s03-sampled-reference-receives-clear-p after-reference)))))))
  :hints (("Goal"
           :use (s03-the-related-source-mac-budget-is-a-natural-clock-count
                 (:instance acl2::s03-the-bounded-reference-release-prefix-fits-the-history-and-clock-budget
                            (acl2::pins pins) (acl2::edge edge) (acl2::rom (acl2::stories260k-fixed-rom))
                            (acl2::reference reference) (acl2::budget (s03-head-clocks-left (s03-head-saved-cursor prior))))
                 (:instance acl2::s03-the-bounded-reference-release-prefix-keeps-every-selected-clock-uncancelled
                            (acl2::pins pins) (acl2::edge edge) (acl2::rom (acl2::stories260k-fixed-rom))
                            (acl2::reference reference) (acl2::budget (s03-head-clocks-left (s03-head-saved-cursor prior))))
                 (:instance acl2::s03-the-next-reference-pin-is-reset-or-clear-when-release-stops-before-the-budget
                            (acl2::pins pins) (acl2::edge edge) (acl2::rom (acl2::stories260k-fixed-rom))
                            (acl2::reference reference) (acl2::budget (s03-head-clocks-left (s03-head-saved-cursor prior))))
                 (:instance s03-a-bounded-prefix-of-binary-pins-is-also-binary
                            (count (acl2::s03-reference-released-prefix-length pins edge (acl2::stories260k-fixed-rom)
                                                                                reference (s03-head-clocks-left (s03-head-saved-cursor prior)))))
                 (:instance s03-a-suffix-of-a-binary-source-history-is-binary
                            (count (acl2::s03-reference-released-prefix-length pins edge (acl2::stories260k-fixed-rom)
                                                                                reference (s03-head-clocks-left (s03-head-saved-cursor prior)))))
                 (:instance s03-the-first-pin-of-a-nonempty-binary-suffix-has-a-binary-reset-input
                            (count (acl2::s03-reference-released-prefix-length pins edge (acl2::stories260k-fixed-rom)
                                                                                reference (s03-head-clocks-left (s03-head-saved-cursor prior)))))
                 (:instance stories260k-fit03-every-released-related-mac-prefix-matches-the-actual-service-records-up-to-and-including-retirement
                            (pins (take (acl2::s03-reference-released-prefix-length pins edge (acl2::stories260k-fixed-rom)
                                                                                    reference (s03-head-clocks-left (s03-head-saved-cursor prior))) pins)))
                 (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                            (rom (acl2::stories260k-fixed-rom))
                            (pins (take (acl2::s03-reference-released-prefix-length pins edge (acl2::stories260k-fixed-rom)
                                                                                    reference (s03-head-clocks-left (s03-head-saved-cursor prior))) pins)))
                 (:instance s03-clock-agreement-is-equivalent-to-the-public-fit03-matching-predicate
                            (rom (acl2::stories260k-fixed-rom))
                            (history (take (acl2::s03-reference-released-prefix-length pins edge (acl2::stories260k-fixed-rom)
                                                                                       reference (s03-head-clocks-left (s03-head-saved-cursor prior))) pins))))
           :in-theory (union-theories '(acl2::len-of-take natp nfix bitp (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
