; Collect the physical providers for the original operand-read schedule.
(in-package "SV")

(include-book "native-reached-rom-clock-inputs" :dir :fit14-v2-rom-inputs
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-reached-exp-clock-inputs" :dir :fit14-v2-special-inputs
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defun s14-check-both-fetch-ages-for-selected-roms (n)
   (if (zp n) t
     (let* ((pc (1- n))
            (age0 (s14-operand-fetch-banks-at-age pc 0))
            (age1 (s14-operand-fetch-banks-at-age pc 1)))
       (and (implies (or (member-eq :weights age0) (member-eq :rotary age0))
                     (< 1 pc))
            (not (member-eq :rotary age1))
            (iff (member-eq :weights age1) (equal pc 1))
            (s14-check-both-fetch-ages-for-selected-roms pc))))))

(local (assert-event (s14-check-both-fetch-ages-for-selected-roms 104)))

(local
 (defthmd s14-checked-fetch-schedule-limits-rom-reads
   (implies (and (natp pc) (natp n) (< pc n) (s14-check-both-fetch-ages-for-selected-roms n))
     (and (implies (or (member-eq :weights (s14-operand-fetch-banks-at-age pc 0))
                       (member-eq :rotary (s14-operand-fetch-banks-at-age pc 0)))
                   (< 1 pc))
          (not (member-eq :rotary (s14-operand-fetch-banks-at-age pc 1)))
          (iff (member-eq :weights (s14-operand-fetch-banks-at-age pc 1)) (equal pc 1))))
   :hints (("Goal" :induct (s14-check-both-fetch-ages-for-selected-roms n)
     :in-theory (e/d (s14-check-both-fetch-ages-for-selected-roms)
                     (s14-operand-fetch-banks-at-age member-equal)))
    ("Subgoal *1/2" :cases ((equal pc (1- n)))))))

(defthmd s14-selected-rom-fetch-is-after-the-token-prefetch
  (implies (and (natp pc) (< pc 104) (or (equal age 0) (equal age 1))
                (member-eq bank '(:weights :rotary))
                (member-eq bank (s14-operand-fetch-banks-at-age pc age)))
    (or (< 1 pc) (and (equal pc 1) (equal age 1))))
  :hints (("Goal" :use ((:instance s14-checked-fetch-schedule-limits-rom-reads (n 104)))
    :in-theory (union-theories '((:e s14-check-both-fetch-ages-for-selected-roms)
          member-equal (:e equal) (:e natp) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-original-schedule-never-reads-an-immediate-bank
   (not (member-eq :immediate (s14-operand-fetch-banks-at-age pc age)))
   :hints (("Goal" :in-theory (enable s14-operand-fetch-banks-at-age)))))

(local
 (defthmd s14-an-unselected-fetch-bank-requires-no-clock-input
   (let* ((old (s14-fetch-storage-prefix :x history powerup))
          (pc (nth 2 (m5d-vg-cursor-view (car old))))
          (age (nfix (acl2::tp-get :age (caddr old)))))
     (implies (not (member-eq bank (s14-operand-fetch-banks-at-age pc age)))
       (s14-reached-fetch-bank-clock-inputs-p bank history powerup rx)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-reached-fetch-bank-clock-inputs-p
           acl2::member-eq-exec$guard-check)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-reached-extra-fetch-banks-join-their-selected-providers
   (implies (and (s14-reached-fetch-bank-clock-input-list-p '(:tape :kc :vc :exp) history powerup rx)
                 (s14-reached-fetch-bank-clock-inputs-p :weights history powerup rx)
                 (s14-reached-fetch-bank-clock-inputs-p :rotary history powerup rx))
     (s14-reached-fetch-bank-clock-input-list-p '(:tape :weights :rotary :kc :vc :exp :immediate)
                                               history powerup rx))
   :hints (("Goal"
     :use ((:instance s14-an-unselected-fetch-bank-requires-no-clock-input (bank :immediate)))
     :in-theory (union-theories '(s14-reached-fetch-bank-clock-input-list-p
           s14-original-schedule-never-reads-an-immediate-bank (:e endp) (:e car) (:e cdr))
        (theory 'minimal-theory))))))

(local
 (defthmd s14-reached-fetch-bank-tests-append
   (iff (s14-reached-fetch-bank-clock-input-list-p (append left right) history powerup rx)
        (and (s14-reached-fetch-bank-clock-input-list-p left history powerup rx)
             (s14-reached-fetch-bank-clock-input-list-p right history powerup rx)))
   :hints (("Goal" :induct (len left)
     :in-theory (enable s14-reached-fetch-bank-clock-input-list-p)))))

(defthmd s14-all-reached-fetch-banks-have-the-original-selected-clock-inputs
  (b* ((rom (acl2::stories260k-fixed-rom))
       (initial (s14-public-native-high (s14-native-cold powerup) 0 1))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old))
       (view (m5d-vg-cursor-view prior))
       (pc (nth 2 view)) (age (nfix (acl2::tp-get :age ref))))
    (implies (and (true-listp history)
                  (s14-ordinary-fetch-old-clock-context-p history powerup rx)
                  (s14-reached-special-fetch-clock-p history powerup rx)
                  (s14-ordinary-fetch-past-scalar-clocks-p *s14-effect-banks* history powerup)
                  (s14-scalar-literal-clock-history-inputs-p :a history 1 rom initial nil (acl2::tp-reset))
                  (s14-terminal-window-witness-p (s14-terminal-window-rank view) winner rom prior ref)
                  (implies (or (< 1 pc) (and (equal pc 1) (equal age 1)))
                    (unsigned-byte-p 9 (s14-scalar-actual-word :token t prior)))
                  (implies (and (equal pc 1) (equal age 1))
                    (s14-fetch-clock-token-matches-the-original-read prior rx
                        (acl2::tp-get :ram ref) (acl2::tp-get :tape ref))))
      (s14-reached-fetch-bank-clock-input-list-p *s14-fetch-history-banks* history powerup rx)))
  :hints (("Goal"
    :use ((:instance s14-reached-ordinary-fetch-inputs-use-the-established-live-clock-readiness
             (banks *s14-effect-banks*) (witness winner))
          s14-reached-special-fetch-inputs-discharge-the-four-dispatcher-cases
          s14-reached-special-fetch-clock-has-the-original-healthy-cursor-and-position
          (:instance s14-selected-rom-fetch-is-after-the-token-prefetch
             (bank :weights) (pc (nth 2 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
             (age (nfix (acl2::tp-get :age (caddr (s14-fetch-storage-prefix :x history powerup))))))
          (:instance s14-selected-rom-fetch-is-after-the-token-prefetch
             (bank :rotary) (pc (nth 2 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
             (age (nfix (acl2::tp-get :age (caddr (s14-fetch-storage-prefix :x history powerup))))))
          (:instance s14-reached-selected-rom-derives-the-bank-clock-inputs (bank :weights))
          (:instance s14-reached-selected-rom-derives-the-bank-clock-inputs (bank :rotary))
          (:instance s14-an-unselected-fetch-bank-requires-no-clock-input (bank :weights))
          (:instance s14-an-unselected-fetch-bank-requires-no-clock-input (bank :rotary))
          s14-reached-extra-fetch-banks-join-their-selected-providers
          (:instance s14-reached-fetch-bank-tests-append
             (left *s14-effect-banks*) (right '(:tape :weights :rotary :kc :vc :exp :immediate)))
          (:instance s14-checked-fetch-schedule-limits-rom-reads (n 104)
             (pc (nth 2 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))))
    :in-theory (union-theories '(s14-reached-special-fetch-clock-p (:e binary-append) (:e natp)
          (:e s14-check-both-fetch-ages-for-selected-roms) (:e subsetp-equal)
          (:e member-equal) (:e equal) (:e endp) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
