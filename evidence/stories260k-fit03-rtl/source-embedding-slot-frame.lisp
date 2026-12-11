(in-package "SV")
(include-book "source-embedding-clock-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-embedding-activation-bank"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-embedding-token-registers"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-uncancelled-core-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-pc-one-store-recipe-frames-the-physical-token-register
  (implies (bitp store)
    (equal (car (svexlist-eval (s14-scalar-write-spec *s14-scalar-bank-list* (caadr (nth 1 *s14-pc-insns*)) store) bindings))
           (4vec-concat 10 (svex-env-lookup "token_q" bindings) 0)))
  :hints (("Goal" :cases ((equal store 1))
           :in-theory (enable (:e s14-scalar-write-spec) bitp svexlist-eval svex-eval svex-apply)))))

(local (defthmd s03-the-scalar-store-inputs-project-the-old-physical-token
  (equal (svex-env-lookup "token_q" (s03-scalar-port-environment t pre)) (s03-head-contact "token_q" pre))
  :hints (("Goal"
           :in-theory (enable s03-scalar-port-environment (:e s03-scalar-locals) (:e s260-child-paths)
                              s03-measured-paths s03-head-contact svex-env-lookup svex-env-fastlookup)))))

(local (defthmd s03-a-nine-bit-token-already-fits-the-ten-bit-physical-token-register
  (implies (unsigned-byte-p 9 token) (equal (4vec-concat 10 token 0) token))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val
                                    bitops::loghead-identity unsigned-byte-p integer-range-p)))))

(local (defthmd s03-an-embedding-edge-does-not-write-the-physical-token-register
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (token (car (s03-saved-scalar-words t prior))))
    (implies (and (unsigned-byte-p 9 token) (equal (s03-head-contact "pc" pre) 1)
                  (bitp (s03-head-contact "store" pre)))
      (equal (car (s03-saved-scalar-words t next)) token)))
  :hints (("Goal"
           :use (stories260k-fit03-the-pre-head-scalar-retirement-updates-exactly-the-reference-destination
                 s03-the-measured-token-and-embedding-operand-are-the-actual-saved-scalar-words
                 (:instance s03-the-scalar-store-inputs-project-the-old-physical-token
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-pc-one-store-recipe-frames-the-physical-token-register
                            (store (s03-head-contact "store" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (bindings (s03-scalar-port-environment t
                                        (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                 (:instance s03-a-nine-bit-token-already-fits-the-ten-bit-physical-token-register
                            (token (car (s03-saved-scalar-words t prior)))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-head-contact (:e svar) (:e natp) (:e <) (:e bitp)) (theory 'minimal-theory))
                        '(mv-nth))
           :do-not-induct t))))

(local (defthmd s03-an-opening-embedding-edge-frames-earlier-activation-lanes-and-the-held-token
  (b* ((entry (list 1 0 1 age lane 0 0 0 pos limit))
       (end (s03-embedding-cursor-successor 1 age lane pos limit))
       (token (car (s03-saved-scalar-words t prior)))
       ((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common))))
    (implies (and (unsigned-byte-p 9 token) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (car (s03-saved-scalar-words t next)) token)
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (implies (and (unsigned-byte-p 6 probe) (or (< age 7) (not (equal probe lane))))
             (equal (s03-physical-pre-normalization-x-word probe next)
                    (s03-physical-pre-normalization-x-word probe prior))))))
  :hints (("Goal"
           :use ((:instance s03-the-opening-source-clock-releases-its-actual-issue-retirement-and-fetch-ports
                            (pc 1) (pins pin))
                 (:instance s03-an-embedding-edge-does-not-write-the-physical-token-register (pins pin))
                 (:instance stories260k-fit03-a-physical-embedding-clock-updates-only-the-retiring-activation-lane-with-the-measured-result
                            (pins pin) (store (if (equal age 7) 1 0))))
           :in-theory (set-difference-theories
                        (union-theories '(unsigned-byte-p integer-range-p (:e expt) (:e bitp) (:e equal) (:e <))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not-induct t))))

(local (defun s03-follow-the-embedding-frame-ages (pins prior common age)
  (if (endp pins) (list prior age)
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (s03-follow-the-embedding-frame-ages (cdr pins) next common (1+ age))))))

(local (defthm s03-a-nonempty-embedding-prefix-advances-one-age-toward-retirement
  (implies (and (consp pins) (natp age) (<= (+ age (len pins)) 7))
    (and (< age 7) (natp (1+ age)) (<= (+ (1+ age) (len (cdr pins))) 7)
         (equal (+ (1+ age) (len (cdr pins))) (+ age (len pins)))))
  :hints (("Goal" :in-theory (enable len)))
  :rule-classes nil))

(defthmd s03-the-embedding-prefix-through-age-seven-frames-the-activation-bank-and-token
  (b* ((entry (list 1 0 1 age lane 0 0 0 pos limit))
       (end (list 1 0 1 (+ age (len pins)) lane 0 0 0 pos limit))
       (token (car (s03-saved-scalar-words t prior)))
       (next (s03-service-state-after-pins pins prior common)))
    (implies (and (unsigned-byte-p 9 token) (unsigned-byte-p 6 probe)
                  (natp age) (<= (+ age (len pins)) 7) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (and (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (equal (car (s03-saved-scalar-words t next)) token)
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end))))
  :hints (("Goal"
           :induct (s03-follow-the-embedding-frame-ages pins prior common age)
           :in-theory (union-theories '((:induction s03-follow-the-embedding-frame-ages)
                                        len endp natp acl2::fix acl2::unicity-of-0 acl2::commutativity-of-+
                                        (:e <) (:e binary-+) (:type-prescription len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-a-nonempty-embedding-prefix-advances-one-age-toward-retirement
                 s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins (car pins)))
                 (:instance s03-an-opening-embedding-edge-frames-earlier-activation-lanes-and-the-held-token
                            (pin (car pins))))
           :in-theory (union-theories '(s03-embedding-cursor-successor endp len natp acl2::fix
                                        (:e equal) (:e <) (:e binary-+))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :expand ((s03-service-state-after-pins pins prior common)))))

(defthm stories260k-fit03-the-complete-embedding-slot-preserves-the-token-and-every-other-activation-lane
  (b* ((entry (list 1 0 1 0 lane 0 0 0 pos limit))
       (end (s03-embedding-cursor-successor 1 7 lane pos limit))
       (token (car (s03-saved-scalar-words t prior)))
       (next (s03-service-state-after-pins pins prior common)))
    (implies (and (unsigned-byte-p 9 token) (unsigned-byte-p 6 probe)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (and (equal (car (s03-saved-scalar-words t next)) token)
           (implies (not (equal probe lane))
             (equal (s03-physical-pre-normalization-x-word probe next)
                    (s03-physical-pre-normalization-x-word probe prior)))
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end))))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length (count 7))
                 (:instance s03-a-single-uncancelled-source-pin-retires-at-the-measured-clock
                            (prior (s03-service-state-after-pins (take 7 pins) prior common)) (pins (nthcdr 7 pins)))
                 (:instance s03-the-embedding-prefix-through-age-seven-frames-the-activation-bank-and-token
                            (age 0) (pins (take 7 pins)))
                 (:instance s03-an-opening-embedding-edge-frames-earlier-activation-lanes-and-the-held-token
                            (age 7) (pin (car (nthcdr 7 pins)))
                            (prior (s03-service-state-after-pins (take 7 pins) prior common))))
           :in-theory (union-theories '((:e equal) (:e <) (:e natp) (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
