(in-package "SV")
(include-book "source-final-normalization-square-row"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-uncancelled-core-split"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-seven-pin-prefixes-have-two-intake-clocks-and-five-work-clocks
  (implies (equal (len prefix) 7)
    (and (equal (list* (car prefix) (cadr prefix) (cddr prefix)) prefix)
         (equal (len (cddr prefix)) 5)))
  :hints (("Goal" :in-theory (enable len)))))

(local (defthmd s03-a-proper-one-pin-tail-has-only-its-first-pin
  (implies (and (true-listp pins) (equal (len pins) 1))
    (and (consp pins) (equal (cdr pins) nil)))
  :hints (("Goal" :cases ((consp pins) (consp (cdr pins))) :in-theory (enable len) :do-not-induct t))))

(local (defthmd s03-a-one-pin-tail-retires-on-the-measured-configured-source-clock
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior (car pins) common))))
    (implies (and (true-listp pins) (equal (len pins) 1)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (and (equal (s03-service-state-after-pins pins prior common) next)
           (equal (car (car pins)) 1) (equal (s03-head-contact "cancel" pre) 0))))
  :hints (("Goal"
           :use (s03-a-proper-one-pin-tail-has-only-its-first-pin
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (pins (car pins))))
           :expand ((s03-service-state-after-pins pins prior common)
                    (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                    (:free (saved) (s03-service-state-after-pins (cdr pins) saved common)))
           :in-theory (union-theories '(true-listp len endp (:e equal) (:e binary-+)
                                        s03-service-state-after-pins s03-released-uncancelled-core-pin-prefix-p)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-eight-released-square-clocks-retire-one-reference-square-with-the-activation-bank-preserved
  (b* ((next (s03-service-state-after-pins pins prior common))
       (entry (list 1 0 91 0 lane 0 0 0 pos pos))
       (expected (s03-final-normalization-cursor-successor 91 7 lane pos))
       (updated (acl2::s14-m1-op :mac sum x x)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe)
                  (true-listp pins) (equal (len pins) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (signed-byte-p 16 x) (acl2::s14-integer-between sum 0 (* lane 1073741824))
                  (equal (nth 0 (s03-normalization-scalars t prior)) sum)
                  (equal (s03-physical-pre-normalization-x-word lane prior) (loghead 16 x)))
      (and (equal (nth 0 (s03-normalization-scalars t next)) updated)
           (acl2::s14-integer-between updated 0 (* (1+ lane) 1073741824))
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (equal (s03-pre-head-saved-cursor next) expected)
           (s14-progress-domain expected))))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length (count 7))
                 (:instance s03-seven-pin-prefixes-have-two-intake-clocks-and-five-work-clocks
                            (prefix (take 7 pins)))
                 (:instance s03-a-one-pin-tail-retires-on-the-measured-configured-source-clock
                            (prior (s03-service-state-after-pins (take 7 pins) prior common))
                            (pins (nthcdr 7 pins)))
                 (:instance stories260k-fit03-a-complete-released-square-row-accumulates-the-actual-activation-and-preserves-the-activation-bank
                            (fetch-pin (car (take 7 pins))) (wait-pin (cadr (take 7 pins)))
                            (work (cddr (take 7 pins))) (retire-pin (car (nthcdr 7 pins)))))
           :in-theory (union-theories '((:e binary-+) (:e <) (:e natp) (:e equal) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
