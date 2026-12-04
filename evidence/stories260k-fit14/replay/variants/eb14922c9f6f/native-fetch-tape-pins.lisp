(in-package "SV")

(include-book "native-fetch-observer-pins" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "routed-tape-pc0-read" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (defthmd s14-fetch-tape-svar-evaluation
  (equal (svex-eval (svex-var name) env) (svex-env-lookup name env))
  :hints (("Goal" :in-theory (enable svex-eval)))))
(local (acl2::set-slow-alist-action nil))

(defund s14-fetch-tape-lane ()
  (nth 46 acl2::*s14-native-event-lanes*))

(local
 (defun s14-fetch-tape-wire (responsep bit)
   (m5d-tap-port-bit (if responsep "tape_word" "tape_addr") bit)))

(local
 (defun s14-fetch-tape-bus (responsep n)
   (if (zp n) nil
     (append (s14-fetch-tape-bus responsep (1- n))
             (list (s14-fetch-tape-wire responsep (1- n)))))))

(local
 (defthm s14-fetch-tape-bus-size
   (equal (len (s14-fetch-tape-bus responsep n)) (nfix n))
   :hints (("Goal" :induct (s14-fetch-tape-bus responsep n)
             :in-theory (enable s14-fetch-tape-bus)))))

(local
 (defthmd s14-fetch-tape-catalog
   (let ((lane (s14-fetch-tape-lane)))
     (and (equal (car lane) :tape)
          (equal (nth 1 lane) 0)
          (equal (nth 2 lane) "chip/service/tape_read_Z")
          (equal (nth 4 lane) (s14-fetch-tape-bus nil 7))
          (equal (nth 6 lane) (s14-fetch-tape-bus t 9))
          (equal (nth 8 lane) 0)))
   :hints (("Goal"
     :in-theory (union-theories '((:e s14-fetch-tape-lane) (:e s14-fetch-tape-bus)
                                 (:e nth) (:e car) (:e cdr))
                                (theory 'minimal-theory))))))

(local
 (defund s14-fetch-tape-wire-equation (responsep bit)
   (let ((wire (s14-fetch-tape-wire responsep bit)))
     (if responsep
         (and (svex-lookup wire (caddr (s14-machine-tables)))
              (equal (m5d-kv-specialize (s14-fetch-actual-post-form wire))
                     (m5d-tap-response-bit-term bit)))
       (and (svex-lookup wire (cadr (s14-machine-tables)))
            (equal (s14-public-pre-contact wire)
                   (svex-rewrite-top
                     (s14-fetch-pin-slice bit
                       (svex-var (s14-public-register-key "tape_addr"))))))))))

(local
 (defun s14-fetch-tape-wire-equations (responsep n)
   (or (zp n)
       (and (s14-fetch-tape-wire-equation responsep (1- n))
            (s14-fetch-tape-wire-equations responsep (1- n))))))

(local (assert-event (s14-fetch-tape-wire-equations nil 7)))
(local (assert-event (s14-fetch-tape-wire-equations t 9)))

(local
 (defthmd s14-fetch-tape-checked-equation-of-every-bit
   (implies (and (natp bit) (natp n) (< bit n)
                 (s14-fetch-tape-wire-equations responsep n))
            (s14-fetch-tape-wire-equation responsep bit))
   :hints (("Goal" :induct (s14-fetch-tape-wire-equations responsep n)
                   :in-theory (enable s14-fetch-tape-wire-equations)))))

(local
 (defthmd s14-fetch-tape-address-bit-is-the-actual-cursor-register-slice
   (implies (and (natp bit) (< bit 7))
     (equal (svex-env-lookup (s14-fetch-tape-wire nil bit)
                             (s14-public-native-pre prior 1 rx))
            (4vec-concat 1
              (4vec-rsh bit (svex-env-lookup (s14-public-register-key "tape_addr") prior))
              0)))
   :hints (("Goal"
     :use ((:instance s14-fetch-tape-checked-equation-of-every-bit (responsep nil) (n 7))
           (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation
               (wire (s14-fetch-tape-wire nil bit)) (rst 1))
           (:instance s14-fetch-pin-slice-evaluates
               (term (svex-var (s14-public-register-key "tape_addr")))
               (env (s14-public-native-base 1 rx prior)))
           (:instance m5d-kv-raw-previous-state-is-the-actual-delayed-register (name "tape_addr")))
     :in-theory (union-theories '(s14-fetch-tape-wire-equation svex-rewrite-top-correct
                                 s14-fetch-tape-svar-evaluation
                                 (:e s14-fetch-tape-wire-equations) (:e natp))
                               (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-fetch-tape-post-pin-is-the-actual-registered-ram-response-bit
  (implies (and (bitp rx) (natp bit) (< bit 9))
    (equal (svex-env-lookup (m5d-tap-port-bit "tape_word" bit)
                            (s14-public-native-post prior 1 rx))
           (m5d-tap-q-bit bit (s14-public-native-high prior 1 rx))))
  :hints (("Goal"
    :use ((:instance s14-fetch-tape-checked-equation-of-every-bit (responsep t) (n 9))
          (:instance s14-fetch-post-snapshot-uses-the-compiled-edge
              (wire (s14-fetch-tape-wire t bit)))
          (:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment
              (term (s14-fetch-actual-post-form (s14-fetch-tape-wire t bit))))
          (:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment
              (term (s14-public-register-form '("tape_ram" . "bp_reg_sync"))))
          (:instance s14-public-fitted-register-on-the-real-rising-edge
              (name '("tape_ram" . "bp_reg_sync")) (rst 1))
          (:instance s14-fetch-pin-slice-evaluates
              (term (m5d-kv-specialize (s14-public-register-form '("tape_ram" . "bp_reg_sync"))))
              (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(s14-fetch-tape-wire-equation s14-fetch-tape-wire
                                 svex-rewrite-top-correct s14-fetch-pin-slice
                                 m5d-tap-response-bit-term m5d-tap-register-key
                                 m5d-tap-q-bit m5d-tap-prior-q natp acl2::nfix-when-natp
                                 (:e s14-fetch-tape-wire-equations) (:e natp) (:e bitp))
                               (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthm s14-fetch-tape-wire-is-a-string
   (stringp (s14-fetch-tape-wire responsep bit))
   :hints (("Goal" :in-theory (enable s14-fetch-tape-wire m5d-tap-port-bit)))))

(local
 (defthmd s14-fetch-tape-single-pin-has-one-bit
   (let ((raw (svex-env-lookup wire snapshot)))
     (implies (and (stringp wire) (equal (4vec-concat 1 raw 0) raw))
       (s14-fetch-one-bit-pins (list wire) snapshot)))
   :hints (("Goal" :in-theory (e/d (s14-fetch-one-bit-pins)
                                   (4vec-concat svex-env-lookup))))))

(local
 (defthm s14-fetch-tape-empty-pins-have-zero-word
   (and (s14-fetch-one-bit-pins nil snapshot)
        (equal (s14-fetch-pin-vector nil snapshot) 0))
   :hints (("Goal" :in-theory (enable s14-fetch-one-bit-pins s14-fetch-pin-vector)))))

(local (in-theory (disable s14-fetch-one-bit-pins s14-fetch-pin-vector)))

(local
 (defthmd s14-fetch-tape-address-prefix
   (let* ((wires (s14-fetch-tape-bus nil n))
          (pre (s14-public-native-pre prior 1 rx))
          (address (svex-env-lookup (s14-public-register-key "tape_addr") prior)))
     (implies (and (natp n) (<= n 7))
       (and (s14-fetch-one-bit-pins wires pre)
            (equal (s14-fetch-pin-vector wires pre) (4vec-concat n address 0)))))
   :hints (("Goal" :induct (s14-fetch-tape-bus nil n)
     :in-theory (e/d (s14-fetch-tape-bus s14-fetch-tape-bus-size
                      s14-fetch-vector-appends-the-next-physical-bit
                      s14-fetch-one-bit-pin-widths-compose
                      s14-fetch-cut-at-the-next-bit s14-fetch-slice-of-slice-is-one-bit
                      s14-fetch-tape-single-pin-has-one-bit s14-fetch-tape-wire-is-a-string
                      4vec-concat-of-0)
                     (4vec-concat svex-env-lookup s14-public-native-pre)))
     ("Subgoal *1/2"
      :use ((:instance s14-fetch-tape-address-bit-is-the-actual-cursor-register-slice
               (bit (1- n))))))))

(local
 (defthmd s14-fetch-tape-one-response-pin-reports-the-same-one-bit-word
   (let* ((wire (m5d-tap-port-bit "tape_word" bit))
          (post (s14-public-native-post prior 1 rx))
          (high (s14-public-native-high prior 1 rx))
          (next (m5d-kv-board-low high next-rx)))
     (implies (and (bitp rx) (natp bit) (< bit 9))
       (and (s14-fetch-one-bit-pins (list wire) post)
            (equal (4vec-concat 1 (svex-env-lookup wire post) 0)
                   (svex-env-lookup wire next)))))
   :hints (("Goal"
     :use (s14-fetch-tape-post-pin-is-the-actual-registered-ram-response-bit
           (:instance m5d-the-nine-original-tape-output-pins-are-the-prior-synchronous-result
               (p bit) (prior (s14-public-native-high prior 1 rx)) (rx next-rx))
           (:instance s14-fetch-tape-single-pin-has-one-bit
               (wire (m5d-tap-port-bit "tape_word" bit))
               (snapshot (s14-public-native-post prior 1 rx))))
     :in-theory (e/d (s14-fetch-slice-of-slice-is-one-bit m5d-tap-q-bit m5d-tap-port-bit)
                    (4vec-concat 4vec-rsh svex-env-lookup s14-public-native-post
                     s14-public-native-high m5d-kv-board-low))
     :do-not-induct t))))

(local
 (defthmd s14-fetch-tape-response-prefix
   (let* ((wires (s14-fetch-tape-bus t n))
          (post (s14-public-native-post prior 1 rx))
          (high (s14-public-native-high prior 1 rx)))
     (implies (and (bitp rx) (natp n) (<= n 9))
       (and (s14-fetch-one-bit-pins wires post)
            (equal (s14-fetch-pin-vector wires post)
                   (m5d-tap-returned-word n high next-rx)))))
   :hints (("Goal" :induct (s14-fetch-tape-bus t n)
     :in-theory (e/d (s14-fetch-tape-bus s14-fetch-tape-bus-size
                      s14-fetch-vector-appends-the-next-physical-bit
                      s14-fetch-one-bit-pin-widths-compose
                      s14-fetch-slice-of-slice-is-one-bit m5d-tap-returned-word s14-fetch-tape-single-pin-has-one-bit
                      s14-fetch-tape-wire-is-a-string s14-fetch-tape-wire m5d-tap-q-bit)
                     (4vec-concat svex-env-lookup s14-public-native-post s14-public-native-high
                      m5d-tap-port-bit m5d-kv-board-low)))
     ("Subgoal *1/2"
      :use ((:instance s14-fetch-tape-one-response-pin-reports-the-same-one-bit-word
               (bit (1- n))))))))


(defthmd s14-fetch-tape-observer-address-is-the-original-position
  (let ((pos (m5d-kv-entry-count "tape_addr" 7 prior))
        (pre (s14-public-native-pre prior 1 rx)))
    (implies (natp pos)
      (equal (s14-lane-address (s14-fetch-tape-lane) nil pre)
             (list :tape pos))))
  :hints (("Goal"
    :use (s14-fetch-tape-catalog s14-fetch-before-and-after-are-native-contact-environments
          (:instance s14-fetch-tape-address-prefix (n 7))
          (:instance s14-fetch-probe-reports-the-known-physical-vector
             (wires (s14-fetch-tape-bus nil 7)) (snapshot (s14-public-native-pre prior 1 rx))))
    :in-theory (union-theories '(s14-lane-address s14-probe-address m5d-kv-entry-count
              natp nfix fix (:e nfix) (:e member-eq) (:e member-equal)
              (:e equal) (:e integerp) acl2::unicity-of-0 acl2::commutativity-of-+)
            (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fetch-tape-observer-returns-the-original-nine-bit-word
  (let* ((high (s14-public-native-high prior 1 rx))
         (post (s14-public-native-post prior 1 rx)))
    (implies (and (bitp rx) (natp (m5d-tap-returned-word 9 high next-rx)))
      (equal (s14-lane-word (s14-fetch-tape-lane) nil post)
             (m5d-tap-returned-word 9 high next-rx))))
  :hints (("Goal"
    :use (s14-fetch-tape-catalog s14-fetch-before-and-after-are-native-contact-environments
          (:instance s14-fetch-tape-response-prefix (n 9))
          (:instance s14-fetch-probe-reports-the-known-physical-vector
             (wires (s14-fetch-tape-bus t 9)) (snapshot (s14-public-native-post prior 1 rx))))
    :in-theory (union-theories '(s14-lane-word (:e equal) (:e natp))
                               (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
