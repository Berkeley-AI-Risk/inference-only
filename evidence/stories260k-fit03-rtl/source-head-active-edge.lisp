(in-package "SV")
(include-book "source-head-state-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-order"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-service-decode"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-service-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-no-fault"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(assert-event
 (equal *s03-head-cursor-dependencies*
   (s03-delay-keys '("age" "bad_issue" "bad_result" "block_first" "block_last" "busy" "cancel" "ell"
                     "final_age" "ii" "jj" "kk" "last_q" "live" "ni" "nj" "nk" "pc" "pos" "rst_n" "start"))))

(defund s03-active-head-inputs (pc age row column ell last-q pos start)
  (list age 0 0 pc 1 1 0 ell (if (equal age 7) 1 0) row column 0 last-q
        1 512 (if (equal pc 98) 1 64) 1 pc pos 1 start))

(defund s03-scheduled-head-clock (pc age row column)
  (cond ((< age 7) (list 1 pc (1+ age) row column 0))
        ((and (equal pc 99) (< column 63)) (list 1 99 0 row (1+ column) 0))
        ((< row 511) (list 1 pc 0 (1+ row) 0 0))
        (t (list (if (equal pc 98) 1 0) 99 0 0 0 0))))

(defund s03-clock-active-head-inputs (pc age row column ell last-q pos start)
  (svexlist-eval (cadr *s03-head-schedule-equations*)
    (append *s03-head-cursor-fixed-clocks*
            (pairlis$ *s03-head-cursor-dependencies*
                      (s03-active-head-inputs pc age row column ell last-q pos start)))))

; These extra contacts belong to the preceding layer and tape loops.
; The head instructions have the same next cursor for every four-state value at these contacts.
(local (fgl::def-fgl-thm s03-physical-clear-cursor-advances-with-inactive-loop-contacts
  (implies (and (unsigned-byte-p 3 age) (unsigned-byte-p 9 row)
                (unsigned-byte-p 10 ell-u) (unsigned-byte-p 10 ell-l)
                (unsigned-byte-p 10 last-q-u) (unsigned-byte-p 10 last-q-l)
                (unsigned-byte-p 10 pos-u) (unsigned-byte-p 10 pos-l)
                (bitp start-u) (bitp start-l))
    (equal (s03-clock-active-head-inputs 98 age row 0
              (4vec ell-u ell-l) (4vec last-q-u last-q-l) (4vec pos-u pos-l) (4vec start-u start-l))
           (s03-scheduled-head-clock 98 age row 0)))
  :rule-classes nil))

(local (fgl::def-fgl-thm s03-physical-mac-cursor-advances-with-inactive-loop-contacts
  (implies (and (unsigned-byte-p 3 age) (unsigned-byte-p 9 row) (unsigned-byte-p 6 column)
                (unsigned-byte-p 10 ell-u) (unsigned-byte-p 10 ell-l)
                (unsigned-byte-p 10 last-q-u) (unsigned-byte-p 10 last-q-l)
                (unsigned-byte-p 10 pos-u) (unsigned-byte-p 10 pos-l)
                (bitp start-u) (bitp start-l))
    (equal (s03-clock-active-head-inputs 99 age row column
              (4vec ell-u ell-l) (4vec last-q-u last-q-l) (4vec pos-u pos-l) (4vec start-u start-l))
           (s03-scheduled-head-clock 99 age row column)))
  :rule-classes nil))

(defthmd s03-live-physical-head-inputs-clock-the-scheduled-cursor
  (implies (and (or (equal pc 98) (equal pc 99))
                (unsigned-byte-p 3 age) (unsigned-byte-p 9 row) (unsigned-byte-p 6 column)
                (or (equal pc 99) (equal column 0))
                (unsigned-byte-p 10 ell-u) (unsigned-byte-p 10 ell-l)
                (unsigned-byte-p 10 last-q-u) (unsigned-byte-p 10 last-q-l)
                (unsigned-byte-p 10 pos-u) (unsigned-byte-p 10 pos-l)
                (bitp start-u) (bitp start-l)
                (equal (s03-measured-paths *s03-head-cursor-pre-paths* pre)
                       (s03-active-head-inputs pc age row column
                          (4vec ell-u ell-l) (4vec last-q-u last-q-l) (4vec pos-u pos-l) (4vec start-u start-l))))
    (equal (s03-clock-the-observed-head-cursor pre) (s03-scheduled-head-clock pc age row column)))
  :hints (("Goal"
           :use (s03-physical-clear-cursor-advances-with-inactive-loop-contacts
                 s03-physical-mac-cursor-advances-with-inactive-loop-contacts)
           :in-theory (union-theories '(s03-clock-the-observed-head-cursor s03-clock-active-head-inputs)
                                      (theory 'minimal-theory)))))

(defthm stories260k-fit03-physical-head-edge-updates-the-saved-logit-cursor
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env)))
    (implies (and (or (equal pc 98) (equal pc 99))
                  (unsigned-byte-p 3 age) (unsigned-byte-p 9 row) (unsigned-byte-p 6 column)
                  (or (equal pc 99) (equal column 0))
                  (unsigned-byte-p 10 ell-u) (unsigned-byte-p 10 ell-l)
                  (unsigned-byte-p 10 last-q-u) (unsigned-byte-p 10 last-q-l)
                  (unsigned-byte-p 10 pos-u) (unsigned-byte-p 10 pos-l)
                  (bitp start-u) (bitp start-l)
                  (equal (s03-measured-paths *s03-head-cursor-pre-paths* pre)
                         (s03-active-head-inputs pc age row column
                            (4vec ell-u ell-l) (4vec last-q-u last-q-l) (4vec pos-u pos-l) (4vec start-u start-l))))
      (equal (s03-head-saved-cursor next) (s03-scheduled-head-clock pc age row column))))
  :hints (("Goal"
           :use (stories260k-fit03-observed-head-cursor-reads-the-saved-state-before-and-after-the-edge
                 (:instance stories260k-fit03-physical-core-cursor-clocks-from-the-observed-head-contacts
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-live-physical-head-inputs-clock-the-scheduled-cursor
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
