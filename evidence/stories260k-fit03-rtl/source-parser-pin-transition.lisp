(in-package "SV")
(include-book "source-parser-and-counter-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-packet-from-receiver"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(defund s03-saved-parser-matches-reference-p (saved partial wait)
  (let ((fields (s03-saved-parser-and-counters saved)))
    (and (s03-parser-prefix-matches-registers-p partial
           (nth 0 fields) (nth 1 fields) (nth 2 fields) (nth 3 fields) (nth 4 fields))
         (implies (equal (cadr partial) 3) (equal (nth 5 fields) wait)))))

(local (defthm s03-the-six-parser-observations-extend-with-the-two-tape-counters
  (equal (s03-measured-paths *s03-parser-and-counter-paths* obs)
         (append (s03-measured-paths *s03-physical-parser-prefix-fields* obs)
                 (s03-measured-paths *s03-tape-counter-state-paths* obs)))
  :hints (("Goal" :in-theory (enable s03-measured-paths)))))

(local (defthmd s03-the-saved-parser-and-counter-fields-preserve-the-six-measured-parser-components
  (implies (equal (s03-saved-parser-and-counters saved)
                  (s03-measured-paths *s03-parser-and-counter-paths* obs))
    (and (equal (nth 0 (s03-saved-parser-and-counters saved))
                (nth 0 (s03-measured-paths *s03-physical-parser-prefix-fields* obs)))
         (equal (nth 1 (s03-saved-parser-and-counters saved))
                (nth 1 (s03-measured-paths *s03-physical-parser-prefix-fields* obs)))
         (equal (nth 2 (s03-saved-parser-and-counters saved))
                (nth 2 (s03-measured-paths *s03-physical-parser-prefix-fields* obs)))
         (equal (nth 3 (s03-saved-parser-and-counters saved))
                (nth 3 (s03-measured-paths *s03-physical-parser-prefix-fields* obs)))
         (equal (nth 4 (s03-saved-parser-and-counters saved))
                (nth 4 (s03-measured-paths *s03-physical-parser-prefix-fields* obs)))
         (equal (nth 5 (s03-saved-parser-and-counters saved))
                (nth 5 (s03-measured-paths *s03-physical-parser-prefix-fields* obs)))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths car-cons cdr-cons nth (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-a-released-nonterminal-physical-edge-carries-the-reference-parser-state-to-the-next-saved-clock
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-source-edge env))
       ((list valid byte) (s03-measured-paths '("rx_valid" "rx_byte") pre))
       (receiver (s03-receiver-state prior))
       ((mv & partial-next wait-next) (acl2::ts-parse (nth 6 (s14-rx-decode receiver)) partial wait)))
    (implies (and (equal (car pins) 1)
                  (s14-rxp receiver)
                  (s03-measured-parser-reference-clock-p pre partial valid byte wait length core-busy sampler-busy))
      (s03-saved-parser-matches-reference-p next partial-next wait-next)))
  :hints (("Goal"
           :use (stories260k-fit03-parser-prefix-and-tape-counters-project-the-actual-prior-and-next-saved-state
                 stories260k-fit03-the-physical-parser-receives-the-byte-from-the-reference-equivalent-uart-state
                 (:instance stories260k-fit03-a-released-physical-parser-edge-preserves-the-reference-packet-prefix-and-settings-deadline
                            (env (s03-source-edge-environment prior pins common))
                            (valid (car (s03-measured-paths '("rx_valid" "rx_byte")
                                           (mv-nth 1 (s03-source-edge (s03-source-edge-environment prior pins common))))))
                            (rx (cadr (s03-measured-paths '("rx_valid" "rx_byte")
                                          (mv-nth 1 (s03-source-edge (s03-source-edge-environment prior pins common)))))))
                 (:instance s03-the-saved-parser-and-counter-fields-preserve-the-six-measured-parser-components
                            (saved (mv-nth 0 (s03-source-edge (s03-source-edge-environment prior pins common))))
                            (obs (mv-nth 2 (s03-source-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-configured-source-edge s03-saved-parser-matches-reference-p)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-a-sampled-reset-establishes-the-saved-parser-reference-relation
  (s03-saved-parser-matches-reference-p
    (mv-nth 0 (s03-configured-source-edge prior (list 0 rx) common)) nil 0)
  :hints (("Goal"
           :use (stories260k-fit03-a-sampled-reset-initializes-the-saved-packet-prefix-and-tape-counters)
           :in-theory (union-theories '(s03-saved-parser-matches-reference-p s03-parser-prefix-matches-registers-p
                                        s03-parser-prefix-p (:e len) (:e true-listp) (:e endp) (:e <)
                                        (:e nth) (:e cdr) (:e car) (:e consp) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
