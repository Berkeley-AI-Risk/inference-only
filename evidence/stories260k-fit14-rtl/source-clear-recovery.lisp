(in-package "SV")

(include-book "source-clear-cancellation" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-v2-step-launch" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(local (value-triple (acl2::tshell-ensure)))

(defun s260-exact-word-tests (xs words)
 (cond ((endp xs) (if (equal words nil) -1 0)) ((atom words) 0)
       (t (svex-call 'bitand (list (svex-call '=== (list (car xs) (car words))) (s260-exact-word-tests (cdr xs) (cdr words)))))))
(defthmd s260-case-word-test
 (implies (and (4vec-p v) (integerp w)) (equal (4vec-=== v w) (if (equal v w) -1 0)))
 :hints (("Goal" :in-theory (enable 4vec-=== 2vec 4vec-fix))))
(defthmd s260-evaluate-case-and-tail
 (implies (and (integerp w) (equal (svex-eval tail env) (if yes -1 0)))
    (equal (svex-eval (svex-call 'bitand (list (svex-call '=== (list x w)) tail)) env)
           (if (and (equal (svex-eval x env) w) yes) -1 0)))
 :hints (("Goal" :cases (yes (equal (svex-eval x env) w))
     :in-theory (e/d (s260-case-word-test s260-literal-word-evaluates svex-apply)
                    (svex-eval svexlist-eval 4vec-=== 4vec-bitand)))))
(defthmd s260-equal-exact-word-list
 (equal (equal (cons h tail) w) (and (consp w) (equal h (car w)) (equal tail (cdr w))))
 :hints (("Goal" :cases ((consp w)))))
(defthmd s260-exact-word-tests-denote
 (implies (integer-listp words) (equal (svex-eval (s260-exact-word-tests xs words) env) (if (equal (svexlist-eval xs env) words) -1 0)))
 :hints (("Goal" :induct (s260-exact-word-tests xs words)
       :expand ((svexlist-eval xs env) (integer-listp words) (s260-exact-word-tests xs words))
       :in-theory (union-theories '(s260-exact-word-tests s260-evaluate-case-and-tail s260-literal-word-evaluates integer-listp (:e svex-eval) (:e integerp)
                 (:e equal) s260-equal-exact-word-list cons-equal endp atom car-cons cdr-cons) (theory 'minimal-theory)))
       ("Subgoal *1/4" :use ((:instance s260-evaluate-case-and-tail (x (car xs)) (w (car words))
                 (tail (s260-exact-word-tests (cdr xs) (cdr words))) (yes (equal (svexlist-eval (cdr xs) env) (cdr words)))))
          :expand ((svexlist-eval xs env) (integer-listp words) (s260-exact-word-tests xs words))
          :in-theory (union-theories '(s260-equal-exact-word-list endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defund s260-when-words-match (test lhs rhs)
 (svex-call '? (list (svex-call '=== (list test 1)) (s260-exact-word-tests lhs rhs) -1)))
(defthmd s260-certified-port-values
 (implies (and (integer-listp rhs) (equal (svex-eval test env) 1)
               (s260-checked-equality-p (svex-rewrite-top (s260-when-words-match test lhs rhs)) -1 proof))
          (equal (svexlist-eval lhs env) rhs))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-lrat-svex-equality
          (a (svex-rewrite-top (s260-when-words-match test lhs rhs))) (b -1)))
    :in-theory (enable svex-eval svex-apply s260-when-words-match s260-exact-word-tests-denote))))
(defund s260-clear-input-paths () '("respond" "kind" "response_token" "sending"))
(defund s260-clear-output-paths () (append '("length" "cached" "rx_index") (s260-cursor-outputs t)))
(defund s260-cleared-state-bits () (append (s260-parked-bits) (s260-before-fetch-zeros)))
(defund s260-clear-expected-words ()
  (append '(1 130 0 0) (repeat (+ (len (s260-clear-output-paths)) (len (s260-cleared-state-bits))) 0)))
(defund s260-clear-control-expressions ()
 (b* ((table (s260-instrumented-ports)) (next (car (s260-machine)))
      (pre (s260-port-rhses (s260-clear-input-paths) table))
      (post (s260-port-rhses (s260-clear-output-paths) table))
      (saved (s260-key-rhses (strip-cars (s260-cleared-state-bits)) next)))
    (s260-specialize-expressions (append pre (s260-raised-expressions (append post saved) next)) '(("clk" . 0) ("rst_n" . 1)))))
(defund s260-clear-wire-expr ()
  (car (s260-specialize-expressions (s260-port-rhses '("clear") (s260-instrumented-ports)) '(("clk" . 0) ("rst_n" . 1)))))
(make-event (s260-lrat-equality-event '*s260-clear-control-lrat*
  (svex-rewrite-top (s260-when-words-match (s260-clear-wire-expr) (s260-clear-control-expressions) (s260-clear-expected-words))) -1))
(defthmd s260-checked-clear-control
 (and (s260-checked-equality-p
        (svex-rewrite-top (s260-when-words-match (s260-clear-wire-expr) (s260-clear-control-expressions) (s260-clear-expected-words))) -1 *s260-clear-control-lrat*)
      (integer-listp (s260-clear-expected-words))
      (s260-projected-paths-known-p (s260-clear-input-paths) (s260-instrumented-ports))
      (s260-projected-paths-known-p (s260-clear-output-paths) (s260-instrumented-ports))
      (s260-key-list-known (strip-cars (s260-cleared-state-bits)) (car (s260-machine))))
 :hints (("Goal" :in-theory (union-theories '((:e s260-checked-equality-p) (:e svex-rewrite-top) (:e s260-when-words-match) (:e integer-listp)
         (:e s260-clear-wire-expr) (:e s260-clear-control-expressions) (:e s260-clear-expected-words) (:e s260-projected-paths-known-p)
         (:e s260-clear-input-paths) (:e s260-clear-output-paths) (:e s260-instrumented-ports) (:e s260-machine) (:e car)
         (:e s260-cleared-state-bits) (:e strip-cars) (:e s260-key-list-known)) (theory 'minimal-theory)))))

(defund s260-observed-clear-words (prior-state pre post)
 (append (s260-port-values (s260-clear-input-paths) pre) (s260-port-values (s260-clear-output-paths) post)
         (s260-key-values (strip-cars (s260-cleared-state-bits)) prior-state)))
(defthmd s260-clear-control-equations-at-samples
 (let* ((lo (s260-driving-env prior 0 1 rx fixed)) (next (car (s260-machine))) (table (s260-instrumented-ports))
        (hi (s260-driving-env (svex-alist-eval next lo) 1 1 rx fixed)))
   (implies (4vec-p rx)
    (equal (svexlist-eval (s260-clear-control-expressions) lo)
           (s260-observed-clear-words (svex-alist-eval next hi) (svex-alist-eval table lo) (svex-alist-eval table hi)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-checked-clear-control (:instance s260-driving-released-low-clock (before prior)))
     :in-theory (union-theories '(s260-observed-clear-words s260-clear-control-expressions svexlist-eval-of-append
        s260-specialized-expressions-denote s260-raised-expressions-denote s260-projected-expressions-denote s260-key-rhses-denote
        (:e 4vec-p)) (theory 'minimal-theory)))))
(defthmd s260-clear-register-and-port-values
 (b* (((mv next pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (4vec-p rx) (equal (s260-pin "clear" pre) 1))
           (equal (s260-observed-clear-words next pre post) (s260-clear-expected-words))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-checked-clear-control s260-clear-control-equations-at-samples s260-specialized-clear-is-observed
         (:instance s260-certified-port-values (test (s260-clear-wire-expr)) (lhs (s260-clear-control-expressions)) (rhs (s260-clear-expected-words))
               (env (s260-driving-env prior 0 1 rx fixed)) (proof *s260-clear-control-lrat*)))
   :in-theory (union-theories '(s260-clear-wire-expr s260-instrumented-rise mv-nth (:e zp) (:e eql) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-split-clear-control-words
 (implies (equal (s260-observed-clear-words next pre post) (s260-clear-expected-words))
   (and (equal (s260-reply-pins pre) '(1 130 0)) (equal (s260-pin "sending" pre) 0)
        (equal (s260-port-values '("length" "cached") post) '(0 0)) (equal (s260-pin "rx_index" post) 0)
        (equal (s260-port-values (s260-cursor-outputs t) post) '(0 0 0 0 0 0 0 0 0 0))
        (s260-binding-agrees-p (s260-parked-bits) next) (s260-binding-agrees-p (s260-before-fetch-zeros) next)))
 :hints (("Goal" :do-not '(preprocess) :in-theory (union-theories '(s260-observed-clear-words s260-reply-pins s260-pin s260-binding-agrees-p s260-key-values
         s260-port-values (:e s260-cleared-state-bits) (:e s260-parked-bits) (:e s260-before-fetch-zeros) (:e strip-cars) (:e s260-clear-input-paths)
         (:e s260-clear-output-paths) (:e s260-cursor-outputs) (:e s260-clear-expected-words) (:e svar) (:e svar-p) (:e car) (:e cdr) (:e integerp)
         s260-equal-exact-word-list (:e atom) (:e consp) (:e endp) binary-append endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-clear-restores-launch-state
 (b* (((mv next pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (4vec-p rx) (equal (s260-pin "clear" pre) 1))
    (and (equal (s260-reply-pins pre) '(1 130 0)) (equal (s260-pin "sending" pre) 0)
         (equal (s260-saved-table next fixed) '(0 0)) (equal (s260-pin "rx_index" post) 0)
         (equal (s260-saved-cursor next fixed) '(0 0 0 0 0 0 0 0 0 0))
         (s260-binding-agrees-p (s260-parked-bits) next) (s260-binding-agrees-p (s260-before-fetch-zeros) next))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-clear-register-and-port-values
         (:instance s260-cursor-on-both-measurements (pins (list 1 rx))) (:instance s260-carry-source-cursor (pins (list 1 rx)))
         (:instance s260-carry-table (pins (list 1 rx)))
         (:instance s260-split-clear-control-words (next (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) fixed)))
              (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))))
    :in-theory (union-theories '(s260-same-service-state) (theory 'minimal-theory)))))

(defthmd s260-reference-accepts-clear
 (b* (((mv next events commit) (acl2::tp-cycle (list 1 rx) edge rom s)))
  (implies (s14-clear-frame-p (s260-nonrunning-frame s))
    (and (not (acl2::tp-get :tx s)) (equal events (list (list :invalidate edge))) (not commit)
         (not (acl2::tp-get :plan next)) (not (acl2::tp-get :tape next)) (not (acl2::tp-get :cached next))
         (not (acl2::tp-get :owner next)) (not (acl2::tp-get :partial next))
         (equal (acl2::tp-get :tx next) (list (acl2::tp-frame 90 130 0) 0))
         (equal (s260-nonrunning-view next) (list (acl2::tp-rx rx (acl2::tp-get :rx s)) nil)))))
 :hints (("Goal" :cases ((acl2::tp-get :tx s))
    :in-theory (union-theories '(s260-nonrunning-frame s260-nonrunning-view s14-m1-clear-dispatch acl2::tp-cycle acl2::tp-dispatch
          s260-reference-get-after-reply s260-reference-get-after-set s260-no-byte-keeps-prefix s260-packet-has-two-values
          (:e acl2::tp-get) (:e acl2::tp-kind) (:e acl2::tp-token) (:e equal) (:e eql) (:e integerp)
          mv-nth (:e zp) (:e car) (:e cdr) car-cons cdr-cons (:e binary-+)) (theory 'minimal-theory)) :do-not-induct t)))
(defthmd s260-reception-of-clear
 (implies (and (equal (nth 0 i) 1) (equal (nth 1 i) rx) (equal (nth 2 i) 0)
               (s14-clear-frame-p (s260-nonrunning-frame s)))
   (equal (s14-ref-clear-step (s260-nonrunning-view s) i)
          (list 1 (list (acl2::tp-rx rx (acl2::tp-get :rx s)) nil))))
 :hints (("Goal" :use (s260-reference-accepts-clear
        (:instance s260-returned-frame-empties-prefix (byte (nth 6 (acl2::tp-get :rx s))) (partial (acl2::tp-get :partial s))))
    :in-theory (union-theories '(s260-nonrunning-view s260-nonrunning-frame s14-ref-clear-step s14-clear-frame-p
          s260-packet-has-two-values mv-nth (:e zp) (:e eql) (:e binary-+) (:e equal) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-matched-transmitter-gives-sending-bit
 (b* ((pins (list 1 rx)) (pre (mv-nth 1 (s260-service-rise prior pins fixed))))
  (implies (and (s14-ghost-agrees (s260-saved-transmitter prior fixed) g) (not (s14-ghost-view g)))
       (equal (nth 2 (s260-front-input pre)) 0)))
 :hints (("Goal" :use ((:instance s260-reference-busy-iff-sending (s (s260-saved-transmitter prior fixed)))
           (:instance s260-carry-transmitter (pins (list 1 rx)))
           (:instance s260-byte-parser-fields-as-pins (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
      :in-theory (union-theories '(s260-byte-parser-fields-as-pins nth (:e zp) (:e binary-+) (:e eql) car-cons cdr-cons) (theory 'minimal-theory)))))
(defund s260-matched-serial-state (prior fixed s g)
  (and (s14-frontp (s260-saved-front prior fixed)) (equal (s14-front-view (s260-saved-front prior fixed)) (s260-nonrunning-view s))
       (s14-ghost-agrees (s260-saved-transmitter prior fixed) g) (equal (s14-ghost-view g) (acl2::tp-get :tx s))))
(defthmd s260-reference-clear-reaches-the-hardware
 (b* ((pins (list 1 rx)) ((mv next pre &) (s260-service-rise prior pins fixed)) (i (s260-front-input pre))
      ((mv ref & &) (acl2::tp-cycle pins edge rom s)))
   (implies (and (bitp rx) (s260-matched-serial-state prior fixed s g) (s260-front-control-permitted i)
                 (s14-clear-frame-p (s260-nonrunning-frame s)))
     (and (equal (s260-pin "clear" pre) 1) (s14-frontp (s260-saved-front next fixed))
          (equal (s14-front-view (s260-saved-front next fixed)) (s260-nonrunning-view ref)))))
 :hints (("Goal" :do-not '(preprocess)
     :use (s260-reference-accepts-clear s260-matched-transmitter-gives-sending-bit
       (:instance s260-measured-clear-and-prefix (pins (list 1 rx))) (:instance s260-carry-front (pins (list 1 rx)))
       (:instance s260-actual-front-external-inputs (pins (list 1 rx))) (:instance s260-reception-of-clear (i (s260-front-input (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))))
     :in-theory (union-theories '(s260-matched-serial-state cons-equal car-cons cdr-cons (:e bitp)) (theory 'minimal-theory)))))

(defthmd s260-clear-requests-acknowledgment
 (let ((pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
   (implies (and (bitp rx) (equal (s260-pin "clear" pre) 1))
      (equal (s260-measured-response pre) '(1 1 130 0))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-clear-restores-launch-state s260-parked-released-reset-pin
          (:instance s260-original-groups-on-both-edges (paths '("respond" "kind" "response_token")) (pins (list 1 rx))))
     :in-theory (union-theories '(s260-measured-response s260-reply-pins s260-same-command-contact (:e s260-original-name-p)
            (:e s260-machine) (:e car) (:e cdr) (:e s260-projected-paths-known-p) (:e cons)
            s260-bit-pins-are-four-state) (theory 'minimal-theory)))))
(defthmd s260-clear-starts-the-reference-reply
 (b* ((p (list 1 rx)) ((mv next pre post) (s260-instrumented-rise prior p fixed))
       (gn (s260-next-command-ghost prior rx fixed g)) (answer (list (acl2::tp-frame 90 130 0) 0)))
   (implies (and (bitp rx) (s14-ghost-agrees (s260-saved-transmitter prior fixed) g) (not (s14-ghost-view g)) (equal (s260-pin "clear" pre) 1))
     (and (s14-ghost-agrees (s260-saved-transmitter next fixed) gn) (equal (s14-ghost-view gn) answer)
          (equal (s260-pin "uart_tx" post) (acl2::tp-tx-pin answer)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-clear-requests-acknowledgment (:instance s260-response-step-on-source (pins (list 1 rx)))
        (:instance s260-v2-response-advance (s (s260-saved-transmitter prior fixed)) (row (s260-measured-response (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))))
     :in-theory (union-theories '(s260-next-command-ghost s260-same-service-state s260-same-command-contact (:e s260-original-name-p) (:e bitp)
             (:e s260-admissible-response-p) (:e s260-reference-response) (:e acl2::tp-tx-pin) (:e acl2::tp-frame)
             car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-clear-reestablishes-the-command-invariant
 (b* ((p (list 1 rx)) ((mv next pre post) (s260-instrumented-rise prior p fixed))
       (i (s260-front-input (mv-nth 1 (s260-service-rise prior p fixed))))
       ((mv ref events commit) (acl2::tp-cycle p edge rom s)) (gn (s260-next-command-ghost prior rx fixed g))
       ((mv record owner) (s260-observe-source-edge pre post edge ghost)))
  (implies (and (bitp rx) (s260-matched-serial-state prior fixed s g) (s260-front-control-permitted i)
                (s14-clear-frame-p (s260-nonrunning-frame s)))
      (and (s260-command-invariant next fixed ref gn) (s260-binding-agrees-p (s260-before-fetch-zeros) next) (not owner)
           (not commit) (equal events (list (list :invalidate edge))) (not (acl2::tp-get :cached ref))
           (equal record (list (list (cons :uart-tx (acl2::tp-tx-pin (acl2::tp-get :tx ref)))) events)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-reference-accepts-clear s260-reference-clear-reaches-the-hardware s260-clear-restores-launch-state
         s260-clear-starts-the-reference-reply stories260k-rtl-every-clear-emits-only-invalidate-and-releases-the-current-step-owner)
     :in-theory (union-theories '(s260-matched-serial-state s260-command-invariant s260-same-service-state s260-same-command-contact
          (:e s260-original-name-p) s260-bit-pins-are-four-state s260-binary-pin-word-is-itself s260-v2-pin-is-binary (:e len) (:e <)
          mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm stories260k-rtl-clear-aborts-any-step-and-resumes-the-v2-command-protocol
 (b* ((p (list 1 rx)) (seq (cons p suffix)) (i (s260-front-input (mv-nth 1 (s260-service-rise prior p fixed))))
      ((mv ref & &) (acl2::tp-cycle p edge rom s)))
  (implies (and (natp edge) (bitp rx) (s260-matched-serial-state prior fixed s g) (s260-front-control-permitted i)
               (s14-clear-frame-p (s260-nonrunning-frame s))
               (acl2::tp-pins-p suffix) (s260-before-accepted-step-p suffix (1+ edge) rom ref))
     (acl2::tp-v2-matches seq (s260-observed-trace seq prior fixed edge ghost) edge rom s)))
 :hints (("Goal" :do-not '(preprocess) :use (s260-clear-reestablishes-the-command-invariant
         (:instance s260-v2-before-step-from-invariant (pins suffix) (edge (1+ edge))
             (prior (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) fixed))) (g (s260-next-command-ghost prior rx fixed g))
             (ghost nil) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s)))))
      :expand ((s260-observed-trace (cons (list 1 rx) suffix) prior fixed edge ghost)
               (:free (r rs) (acl2::tp-v2-matches (cons (list 1 rx) suffix) (cons r rs) edge rom s)))
      :in-theory (union-theories '(s260-records-match-their-own-effects car-cons cdr-cons len true-listp (:e len) (:e true-listp) (:e consp)
         (:e binary-+) (:e equal) natp nfix endp atom) (theory 'minimal-theory)))) :rule-classes nil)
