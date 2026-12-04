(in-package "SV")

(include-book "native-fetch-tape-pins" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-fetch-values" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-fetch-pc0-position-is-on-the-live-tape
   (implies (s14-progress-domain (list 1 0 0 0 i j k ell pos limit))
     (and (natp pos) (< pos 128) (m5d-tap-index-p pos 0)))
   :hints (("Goal" :in-theory (e/d (s14-progress-domain m5d-tap-index-p unsigned-byte-p)
                                    (s14-progress-decode))
                    :do-not-induct t))))

(local
 (defthmd s14-fetch-tape-position-in-the-fitted-cursor
   (equal (nth 8 (m5d-vg-cursor-view prior)) (m5d-kv-entry-count "tape_addr" 7 prior))
   :hints (("Goal" :in-theory (enable m5d-vg-cursor-view s14-public-read-fields
                                    s14-public-previous-term m5d-kv-entry-count
                                    s14-public-limit-term svex-eval svexlist-eval
                                    svex-apply svex-quote->val svex-kind)
                    :do-not-induct t))))

(local
 (defthmd s14-fetch-pc0-observer-enable-is-the-real-tape-read
   (let ((pre (s14-public-native-pre prior 1 rx))
         (view (list 1 0 0 0 i j k ell pos limit)))
     (implies (and (equal (m5d-vg-cursor-view prior) view) (s14-progress-domain view)
                   (m5d-vg-uncancelled prior rx) (m5d-vg-healthy-contacts prior rx)
                   (m5d-tap-read-typed prior rx))
       (equal (s14-probe-bit (nth 2 (s14-fetch-tape-lane)) pre) 1)))
   :hints (("Goal"
     :use ((:instance m5d-tape-native-read-signal-in-running-cursor-coordinates (pc 0) (age 0))
           (:instance m5d-kv-actual-probe-is-in-the-original-board-half-clock
                      (name "chip/service/tape_read_Z"))
           (:instance s14-reset-contact-is-real-probe-when-known
                      (wire "chip/service/tape_read_Z") (snapshot (s14-public-native-pre prior 1 rx)))
           (:instance s14-fetch-before-and-after-are-native-contact-environments))
     :in-theory (union-theories '(m5d-tap-read-typed (:e m5d-tap-scheduled-read) s14-public-native-pre s14-native-observed-rise
                                 mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons s14-reset-contact
                                 (:e s14-fetch-tape-lane) (:e nth) (:e svex-lookup)
                                 (:e s14-machine-tables) (:e car) (:e cdr)
                                 (:e stringp) (:e bitp) (:e booleanp))
                                (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-fit14-pc0-observer-carries-the-literal-original-copy-argument
  (let* ((view (list 1 0 0 0 i j k ell pos limit))
         (lane (s14-fetch-tape-lane))
         (pre (s14-public-native-pre prior 1 rx))
         (post (s14-public-native-post prior 1 rx))
         (tx (acl2::m5d-cursor-transaction 0 i j k ell pos ram rom tape)))
    (implies (and (bitp rx) (m5d-tap-read-typed prior rx)
                  (m5d-vg-healthy-contacts prior rx) (m5d-vg-uncancelled prior rx)
                  (equal (m5d-vg-cursor-view prior) view) (s14-progress-domain view)
                  (m5d-tap-valid-prefix tape prior) (< pos (len tape))
                  (natp (nth pos tape)))
      (and (equal (s14-probe-bit (nth 2 lane) pre) 1)
           (equal (s14-lane-address lane nil pre) (caaadr tx))
           (equal (s14-lane-word lane nil post) (cadar (cadr tx))))))
  :hints (("Goal"
    :use (s14-fetch-pc0-position-is-on-the-live-tape
          s14-fetch-pc0-observer-enable-is-the-real-tape-read
          s14-fetch-tape-position-in-the-fitted-cursor
          s14-fetch-tape-observer-address-is-the-original-position
          (:instance m5d-the-original-routed-pc0-tape-output-equals-the-literal-m1-copy-operand-and-result (next-rx rx))
          (:instance acl2::m5d-literal-pc-zero-is-the-m1-tape-to-token-copy
                     (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell)
                     (acl2::pos pos) (acl2::ram ram) (acl2::rom rom) (acl2::tape tape))
          (:instance s14-fetch-tape-observer-returns-the-original-nine-bit-word (next-rx rx)))
    :in-theory (union-theories '(natp nth acl2::ifix car-cons cdr-cons
                                (:e equal) (:e zp) (:e binary-+))
                               (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-pc0-fitted-tape-row-supplies-the-original-argument-routing
  (let* ((view (list 1 0 0 0 i j k ell pos limit))
         (pre (s14-public-native-pre prior 1 rx))
         (post (s14-public-native-post prior 1 rx))
         (rows (s14-active-physical-rows (list (s14-fetch-tape-lane)) 46 nil pre post))
         (tx (acl2::m5d-cursor-transaction 0 i j k ell pos ram rom tape)))
    (implies (and (bitp rx) (m5d-tap-read-typed prior rx)
                  (m5d-vg-healthy-contacts prior rx) (m5d-vg-uncancelled prior rx)
                  (equal (m5d-vg-cursor-view prior) view) (s14-progress-domain view)
                  (m5d-tap-valid-prefix tape prior) (< pos (len tape))
                  (natp (nth pos tape)))
      (s14-fetch-each-argument-routed-p '(:tape) rows (cadr tx))))
  :hints (("Goal"
    :use (s14-fit14-pc0-observer-carries-the-literal-original-copy-argument
          s14-fetch-pc0-position-is-on-the-live-tape
          (:instance acl2::m5d-literal-pc-zero-is-the-m1-tape-to-token-copy
                     (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell)
                     (acl2::pos pos) (acl2::ram ram) (acl2::rom rom) (acl2::tape tape)))
    :in-theory (union-theories '(s14-fetch-each-argument-routed-p s14-role-name
                                s14-active-physical-rows assoc-equal (:e nfix)
                                (:e s14-fetch-tape-lane) (:e car) (:e cdr)
                                (:e equal) (:e atom) (:e endp) (:e consp)
                                nth car-cons cdr-cons (:e zp) (:e binary-+))
                               (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
