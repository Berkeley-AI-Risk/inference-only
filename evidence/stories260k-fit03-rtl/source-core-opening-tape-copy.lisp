(in-package "SV")
(include-book "source-core-tape-fetch-hold"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-embedding-token-registers"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-embedding-slot-result"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-binary-tape-write-address-p (pre)
  (let* ((inputs (s03-measured-tape-primitive-inputs pre))
         (write (svex-env-lookup "we" inputs)))
    (and (bitp write) (implies (equal write 1) (unsigned-byte-p 8 (svex-env-lookup "slot" inputs))))))

(local (defthmd s03-a-nine-bit-opening-token-also-fits-both-physical-result-registers
  (implies (unsigned-byte-p 9 token)
    (and (unsigned-byte-p 64 token) (unsigned-byte-p 10 token)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(local (defthmd s03-a-five-clock-released-opening-work-segment-has-its-first-issue-pin
  (implies (equal (len pins) 5) (consp pins))
  :hints (("Goal" :cases ((consp pins)) :in-theory (enable len) :do-not-induct t))))

(local (defthmd s03-an-opening-copy-entry-has-a-defined-seven-bit-tape-position
  (implies (s14-progress-domain (list 1 0 0 0 0 0 0 0 pos limit))
    (unsigned-byte-p 7 pos))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 0 0 0 0 0 0 pos limit))))
           :in-theory (union-theories '(len true-listp car-cons cdr-cons nth (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-two-opening-copy-intake-clocks-deliver-the-logical-tape-word-and-issue-cursor
  (b* (((mv after-fetch fetch &) (s03-trained-work-edge prior fetch-pin))
       ((mv after-wait waiting &) (s03-trained-work-edge after-fetch wait-pin))
       (entry (list 1 0 0 0 0 0 0 0 pos limit))
       (issue (list 1 0 0 2 0 0 0 0 pos limit)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (car fetch-pin) 1) (bitp (cadr fetch-pin)) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (bitp (cadr wait-pin)) (equal (s03-head-contact "cancel" waiting) 0)
                  (s03-binary-tape-write-address-p fetch) (s03-binary-tape-write-address-p waiting)
                  (s03-saved-tape-matches-logical-tape-p tape prior) (< pos (len tape)))
      (and (equal (s03-saved-tape-fetch after-wait) (nth pos tape))
           (equal (s03-pre-head-saved-cursor after-wait) issue) (s14-progress-domain issue))))
  :hints (("Goal"
           :use (s03-an-opening-copy-entry-has-a-defined-seven-bit-tape-position
                 (:instance s03-the-two-released-opening-clocks-drive-the-measured-fetches-and-reach-issue
                            (pc 0) (lane 0) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-the-live-pc-zero-intake-clock-fetches-the-current-position-from-the-physical-tape
                            (pins fetch-pin) (position pos))
                 (:instance stories260k-fit03-the-configured-tape-read-holds-its-saved-token-after-the-entry-fetch
                            (pins wait-pin) (age 1) (pc 0) (live 1) (position pos)
                            (prior (mv-nth 0 (s03-trained-work-edge prior fetch-pin)))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-trained-work-edge s03-binary-tape-write-address-p len true-listp
                                          car-cons cdr-cons (:e bitp) (:e unsigned-byte-p) (:e <) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not-induct t))))

(local (defthmd s03-the-opening-copy-work-phase-retains-the-issued-word-through-physical-token-retirement
  (b* ((common (s260-source-configuration))
       (before-retire (s03-service-state-after-pins work prior common))
       ((mv next retire &) (s03-work-edge (s03-source-edge-environment before-retire retire-pin common)))
       (entry (list 1 0 0 2 0 0 0 0 pos limit))
       (end (list 1 0 1 0 0 0 0 0 pos limit))
       (token (s03-saved-tape-fetch prior)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (unsigned-byte-p 9 token) (equal (len work) 5)
                  (s03-released-uncancelled-core-pin-prefix-p work prior common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retire) 0))
      (and (equal (car (s03-saved-scalar-words t next)) token)
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end))))
  :hints (("Goal"
           :use ((:instance s03-a-nine-bit-opening-token-also-fits-both-physical-result-registers (token (s03-saved-tape-fetch prior)))
                 (:instance s03-a-five-clock-released-opening-work-segment-has-its-first-issue-pin (pins work))
                 (:instance s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                            (pins work) (common (s260-source-configuration)))
                 (:instance s03-the-opening-source-clock-releases-its-actual-issue-retirement-and-fetch-ports
                            (pc 0) (lane 0) (age 2) (pins (car work)) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-a-physical-copy-issue-captures-the-saved-tape-token-in-the-simple-alu
                            (pins (car work)) (common (s260-source-configuration)))
                 (:instance s03-five-released-opening-work-clocks-deliver-the-issued-word-to-the-measured-retirement
                            (pc 0) (lane 0) (word (s03-saved-tape-fetch prior)) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-the-retiring-physical-tape-copy-saves-the-token-for-the-embedding-loop
                            (pins retire-pin) (common (s260-source-configuration))
                            (prior (s03-service-state-after-pins work prior (s260-source-configuration)))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-embedding-cursor-successor (:e bitp) (:e unsigned-byte-p) (:e <) (:e equal) (:e binary-+))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not-induct t))))

(defthm stories260k-fit03-eight-released-opening-copy-clocks-store-the-logical-tape-token-and-reach-the-embedding-loop
  (b* ((common (s260-source-configuration))
       (next (s03-service-state-after-pins pins prior common))
       ((mv after-fetch fetch &) (s03-trained-work-edge prior (car pins)))
       ((mv & waiting &) (s03-trained-work-edge after-fetch (cadr pins)))
       (entry (list 1 0 0 0 0 0 0 0 pos limit))
       (end (list 1 0 1 0 0 0 0 0 pos limit))
       (token (nth pos tape)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (bitp (cadr (car pins))) (bitp (cadr (cadr pins)))
                  (s03-binary-tape-write-address-p fetch) (s03-binary-tape-write-address-p waiting)
                  (s03-saved-tape-matches-logical-tape-p tape prior) (< pos (len tape)) (unsigned-byte-p 9 token))
      (and (equal (car (s03-saved-scalar-words t next)) token)
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end))))
  :hints (("Goal"
           :use ((:instance s03-an-eight-pin-uncancelled-source-slot-splits-at-the-physical-issue-and-retirement-boundaries
                            (common (s260-source-configuration)))
                 (:instance s03-the-two-opening-copy-intake-clocks-deliver-the-logical-tape-word-and-issue-cursor
                            (fetch-pin (car pins)) (wait-pin (cadr pins)))
                 (:instance s03-the-opening-copy-work-phase-retains-the-issued-word-through-physical-token-retirement
                            (prior (mv-nth 0 (s03-trained-work-edge
                                     (mv-nth 0 (s03-trained-work-edge prior (car pins))) (cadr pins))))
                            (work (take 5 (cddr pins))) (retire-pin (car (nthcdr 5 (cddr pins))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-trained-work-edge) (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
