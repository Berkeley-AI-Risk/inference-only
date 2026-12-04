(in-package "SV")
(include-book "native-terminal-source" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)
(include-book "native-winner-selection" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "routed-service-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)

(include-book "native-cursor-observed" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local (include-book "ihs/logops-lemmas" :dir :system))

(defthmd s14-pc101-initializes-the-actual-delayed-winner-to-zero
  (implies (s14-winner-six-physical-clocks initial 101 issue mid store)
    (equal (svex-env-lookup (s14-public-register-key "winner")
             (s14-winner-drive initial (cons issue (append mid (list store)))))
           0))
  :hints (("Goal" :use ((:instance
      s14-winner-six-real-clock-history-publishes-exact-zero-or-the-logit-argmax
      (site 101)))
    :in-theory (theory 'minimal-theory))))

; The qualifying publication is PC102 on lane 511, followed immediately by
; the seven PC103 rising edges at ages 0 through 6. Its four operand words
; are sampled at the actual PC102 age-2 issue clock.
(defun s14-final-winner-issue-operands-match (initial issue rom ref)
  (let* ((w (s14-winner-native-issue-words initial (car issue) (cadr issue)))
         (ram (acl2::tp-get :ram ref))
         (tape (acl2::tp-get :tape ref)))
    (and (integer-listp w)
         (equal (logext 40 (nth 0 w)) (acl2::tp-read '(:logit 511) ram rom tape))
         (equal (logext 48 (nth 1 w)) (acl2::tp-read '(:best) ram rom tape))
         (equal (nth 2 w) 511)
         (unsigned-byte-p 9 (nth 3 w))
         (equal (nth 3 w) (s14-m1-retained-winner ref rom)))))

(local
 (defthmd s14-last-pc102-argmax-agrees-with-the-original-issue
   (let ((w (s14-winner-native-issue-words initial (car issue) (cadr issue))))
     (implies (s14-final-winner-issue-operands-match initial issue rom ref)
       (and (integer-listp w)
            (unsigned-byte-p 9 (s14-final-lane-source-winner rom ref))
            (equal (s14-winner-signed-argmax w) (s14-final-lane-source-winner rom ref)))))
   :hints (("Goal" :in-theory (union-theories
     '(s14-final-winner-issue-operands-match s14-winner-signed-argmax
       s14-final-lane-source-winner (:e unsigned-byte-p))
     (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defun s14-pc103-before-terminal-clocks (age prior samples)
  (declare (xargs :measure (len samples)
                  :hints (("Goal" :in-theory (enable len) :do-not '(preprocess)))))
  (if (endp samples)
      (equal age 7)
    (let* ((pins (car samples))
           (rst (car pins)) (rx (cadr pins))
           (p (s14-winner-native-command-fields prior rst rx)))
      (and (s14-pc103-before-terminal-clocks (1+ age)
             (s14-public-native-high prior rst rx) (cdr samples))
           (natp age) (< age 7)
           (s14-winner-known-pins pins)
           (s14-winner-live-at p 103 age)))))

(defthmd s14-terminal-winner-low-nine-is-identity-on-a-nine-bit-word
  (implies (unsigned-byte-p 9 word)
    (equal (4vec-concat 9 word 0) word))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec 4vec->upper 4vec->lower
                                    2vec-p 2vec->val)
    :do-not-induct t)))

(local
 (defthmd s14-a-live-pc103-clock-holds-the-known-delayed-winner
   (let ((p (s14-winner-native-command-fields prior rst rx))
         (word (svex-env-lookup (s14-public-register-key "winner") prior)))
     (implies (and (natp age) (bitp rst) (bitp rx)
                   (s14-winner-live-at p 103 age) (unsigned-byte-p 9 word))
       (equal (svex-env-lookup (s14-public-register-key "winner")
                 (s14-public-native-high prior rst rx))
              word)))
   :hints (("Goal"
     :use (s14-fitted-winner-updates-from-actual-result-at-the-two-stores-and-frames-all-other-clocks)
     :in-theory (union-theories '(s14-winner-live-at s14-winner-public-domain
       s14-winner-public-gate s14-winner-digital-gate
       s14-terminal-winner-low-nine-is-identity-on-a-nine-bit-word
       (:e bitp) natp (:e <) (:e equal))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-seven-real-pc103-preterminal-edges-hold-the-delayed-winner
  (let ((word (svex-env-lookup (s14-public-register-key "winner") prior)))
    (implies (and (s14-pc103-before-terminal-clocks age prior samples)
                  (unsigned-byte-p 9 word))
      (equal (svex-env-lookup (s14-public-register-key "winner")
                (s14-winner-drive prior samples)) word)))
  :hints (("Goal" :induct (s14-pc103-before-terminal-clocks age prior samples)
    :in-theory (union-theories '(s14-pc103-before-terminal-clocks
      s14-winner-known-pins s14-winner-drive
      s14-a-live-pc103-clock-holds-the-known-delayed-winner)
      (theory 'minimal-theory)))))

(defun s14-terminal-original-run (samples edge rom ref)
  (if (endp samples) ref
    (s14-terminal-original-run (cdr samples) edge rom
      (acl2::m5ds-next (car samples) edge rom ref))))

(defun s14-terminal-original-live-windowp (samples edge rom ref)
  (if (endp samples)
      (acl2::m5d-engine-valid rom ref)
    (and (s14-terminal-original-live-windowp (cdr samples) edge rom
           (acl2::m5ds-next (car samples) edge rom ref))
         (acl2::m5d-engine-valid rom ref)
         (equal (acl2::m5ds-phase (car samples) ref) :run))))

(local
 (defthmd s14-original-live-window-preserves-final-ram-and-tape-one-clock
   (let ((next (acl2::m5ds-next pins edge rom ref)))
     (implies (and (equal (acl2::m5ds-phase pins ref) :run)
                   (acl2::m5d-engine-valid rom ref)
                   (acl2::m5d-engine-valid rom next))
       (and (equal (acl2::m5d-final-ram rom next) (acl2::m5d-final-ram rom ref))
            (equal (acl2::tp-get :tape next) (acl2::tp-get :tape ref)))))
   :hints (("Goal"
     :use ((:instance acl2::m5ds-original-cycle-on-a-running-clock-is-precisely-the-prepared-engine
              (acl2::s ref) (acl2::pins pins) (acl2::edge edge) (acl2::rom rom))
           (:instance acl2::m5d-pipeline-numerical-step
              (acl2::s (acl2::m5ds-serial-prepared (cadr pins) ref)) (acl2::rom rom))
           (:instance acl2::m5ds-serial-preparation-preserves-the-complete-live-engine-condition
              (acl2::s ref) (acl2::rx (cadr pins)) (acl2::rom rom))
           (:instance acl2::m5ds-serial-preparation-preserves-original-engine-registers
              (acl2::s ref) (acl2::rx (cadr pins)) (acl2::k :plan))
           (:instance acl2::m5ds-serial-preparation-preserves-original-engine-registers
              (acl2::s ref) (acl2::rx (cadr pins)) (acl2::k :index))
           (:instance acl2::m5ds-serial-preparation-preserves-original-engine-registers
              (acl2::s ref) (acl2::rx (cadr pins)) (acl2::k :ram))
           (:instance acl2::m5ds-serial-preparation-preserves-original-engine-registers
              (acl2::s ref) (acl2::rx (cadr pins)) (acl2::k :tape)))
     :in-theory (union-theories '(acl2::m5d-final-ram acl2::m5d-engine-valid
        (:e member-eq)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-original-live-window-preserves-final-ram-and-tape
   (let ((end (s14-terminal-original-run samples edge rom ref)))
     (implies (s14-terminal-original-live-windowp samples edge rom ref)
       (and (acl2::m5d-engine-valid rom ref)
            (equal (acl2::m5d-final-ram rom end) (acl2::m5d-final-ram rom ref))
            (equal (acl2::tp-get :tape end) (acl2::tp-get :tape ref)))))
   :hints (("Goal" :induct (s14-terminal-original-live-windowp samples edge rom ref)
     :in-theory (union-theories '(s14-terminal-original-live-windowp
       s14-terminal-original-run s14-original-live-window-preserves-final-ram-and-tape-one-clock)
       (theory 'minimal-theory))))))

(defun s14-terminal-winner-windowp
    (initial issue mid store suffix edge rom issue-ref prior ref)
  (let* ((view (m5d-vg-cursor-view initial))
         (publication (cons issue (append mid (list store))))
         (samples (append publication suffix))
         (winner-written (s14-winner-drive initial publication)))
    (and (equal view (list 1 0 102 2 511 0 0 (nth 7 view) (nth 8 view) (nth 9 view)))
         (equal (acl2::m5d-reference-cursor issue-ref) (acl2::m5d-logical-cursor view))
         (s14-final-winner-issue-operands-match initial issue rom issue-ref)
         (s14-winner-six-physical-clocks initial 102 issue mid store)
         (s14-pc103-before-terminal-clocks 0 winner-written suffix)
         (equal prior (s14-winner-drive winner-written suffix))
         (s14-terminal-original-live-windowp samples edge rom issue-ref)
         (equal ref (s14-terminal-original-run samples edge rom issue-ref)))))

(defthmd s14-final-pc102-winner-is-retained-to-the-aligned-original-terminal-clock
  (implies (and (s14-terminal-winner-windowp initial issue mid store suffix edge
                  rom issue-ref prior ref)
                (equal (acl2::m5d-reference-cursor ref)
                  (acl2::m5d-logical-cursor (list 1 0 103 7 511 0 0 ell pos limit))))
    (and (unsigned-byte-p 9 (s14-m1-retained-winner ref rom))
         (equal (svex-env-lookup (s14-public-register-key "winner") prior)
                (s14-m1-retained-winner ref rom))))
  :hints (("Goal"
    :use ((:instance s14-last-pc102-argmax-agrees-with-the-original-issue (ref issue-ref))
         (:instance s14-winner-six-real-clock-history-publishes-exact-zero-or-the-logit-argmax
           (site 102))
         (:instance s14-seven-real-pc103-preterminal-edges-hold-the-delayed-winner
           (age 0) (prior (s14-winner-drive initial (cons issue (append mid (list store)))))
           (samples suffix))
         (:instance s14-original-live-window-preserves-final-ram-and-tape
           (samples (append (cons issue (append mid (list store))) suffix)) (ref issue-ref))
         (:instance s14-final-lane-source-cursor-determines-the-final-ram-winner
           (ref issue-ref) (pc 102) (age 2)
           (ell (nth 7 (m5d-vg-cursor-view initial)))
           (pos (nth 8 (m5d-vg-cursor-view initial)))
           (limit (nth 9 (m5d-vg-cursor-view initial))))
         (:instance s14-final-lane-source-cursor-determines-the-final-ram-winner
           (pc 103) (age 7)))
    :in-theory (union-theories '(s14-terminal-winner-windowp
      (:e equal) (:e car) (:e cdr) (:e cons) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
