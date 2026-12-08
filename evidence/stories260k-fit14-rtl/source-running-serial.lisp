(in-package "SV")

(include-book "source-clear-recovery" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-v2-first-read" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-v2-refinement" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(defthmd s260-engine-serial-fields
 (b* (((mv next & commit) (acl2::tp-engine rom s)))
    (and (equal (acl2::tp-get :rx next) (acl2::tp-get :rx s))
         (equal (acl2::tp-get :partial next) (if commit nil (acl2::tp-get :partial s)))
         (equal (acl2::tp-get :tx next) (if commit (list (acl2::tp-frame 90 129 (cadr commit)) 0) (acl2::tp-get :tx s)))))
 :hints (("Goal" :do-not-induct t :do-not '(preprocess)
     :in-theory (union-theories '(acl2::tp-engine s260-reference-get-after-set s260-reference-get-after-reply
           mv-nth (:e equal) (:e zp) (:e consp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))
(defund s260-reference-parser-rest (s)
 (b* (((mv & rest) (acl2::tp-packet (nth 6 (acl2::tp-get :rx s)) (acl2::tp-get :partial s)))) rest))
(defund s260-running-serial-view (rx s done)
 (list (acl2::tp-rx rx (acl2::tp-get :rx s)) (if (eql done 1) nil (s260-reference-parser-rest s))))
(defthmd s260-reference-running-serial-fields
 (b* (((mv next & commit) (acl2::tp-cycle (list 1 rx) edge rom s)))
   (implies (and (not (acl2::tp-get :tx s)) (acl2::tp-get :plan s) (not (s14-clear-frame-p (s260-nonrunning-frame s))))
     (and (equal (s260-nonrunning-view next) (s260-running-serial-view rx s (if commit 1 0)))
          (equal (acl2::tp-get :tx next) (and commit (list (acl2::tp-frame 90 129 (cadr commit)) 0))))))
 :hints (("Goal" :do-not-induct t :do-not '(preprocess)
   :use ((:instance s260-engine-serial-fields (s (acl2::tp-set :partial (s260-reference-parser-rest s) (acl2::tp-set :rx (acl2::tp-rx rx (acl2::tp-get :rx s)) s)))))
   :in-theory (union-theories '(s260-engine-serial-fields s260-reference-get-after-set s260-reference-get-after-reply acl2::tp-cycle
         acl2::tp-dispatch s260-nonrunning-view s260-nonrunning-frame s14-m1-clear-dispatch s260-reference-parser-rest s260-running-serial-view
         s260-packet-has-two-values mv-nth (:e binary-+) (:e equal) (:e eql) (:e zp) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-running-parser-projection
 (implies (and (equal (nth 0 i) 1) (equal (nth 1 i) rx) (equal (nth 2 i) 0) (not (acl2::tp-get :tx s)))
    (and (equal (s260-command-frame (s260-nonrunning-view s) i) (s260-nonrunning-frame s))
         (equal (s14-ref-clear-step (s260-nonrunning-view s) i)
               (list (if (s14-clear-frame-p (s260-nonrunning-frame s)) 1 0) (s260-running-serial-view rx s (nth 4 i))))))
 :hints (("Goal" :in-theory (union-theories '(s260-command-frame s260-nonrunning-frame s260-nonrunning-view s14-ref-clear-step
       s260-reference-parser-rest s260-running-serial-view s260-packet-has-two-values (:e eql) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-busy-actions-without-clear
 (implies (and (bitp done) (not (s14-clear-frame-p frame)))
   (and (equal (s260-reference-actions frame 1 done length) (list 0 0 0 done))
        (implies (eql done 1) (equal (s260-reference-reply-kind frame 1 done length) 129))))
 :hints (("Goal" :cases ((equal done 1)) :in-theory (union-theories '(s260-reference-actions s260-reference-reply-kind s260-packet-kind-p s14-m1-clear-dispatch
    bitp nth (:e zp) (:e binary-+) (:e equal) (:e eql) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-compute-service-inputs
 (b* ((p (list 1 rx)) (pre (mv-nth 1 (s260-service-rise prior p fixed))) (i (s260-front-input pre)))
  (implies (and (bitp rx) (bitp done) (equal (s260-pin "busy" pre) 1) (equal (s260-pin "done" pre) done)
       (unsigned-byte-p 8 (s260-pin "length" pre)) (s260-matched-serial-state prior fixed s g) (not (acl2::tp-get :tx s)))
    (and (s14-control-samplep i) (s260-front-control-permitted i)
         (equal (nth 0 i) 1) (equal (nth 1 i) rx) (equal (nth 2 i) 0) (equal (nth 3 i) 1) (equal (nth 4 i) done))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-actual-front-external-inputs (pins (list 1 rx))) s260-matched-transmitter-gives-sending-bit
         (:instance s260-byte-parser-fields-as-pins (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
    :in-theory (union-theories '(s260-matched-serial-state s260-front-control-permitted s14-control-samplep s260-bit-pins-are-four-state
          unsigned-byte-p integer-range-p bitp nth (:e bitp) (:e zp) (:e expt) (:e integerp) (:e <) (:e binary-+)
            car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-run-nth-cons (equal (nth n (cons a b)) (if (zp n) a (nth (1- n) b))) :hints (("Goal" :expand ((nth n (cons a b))))))
(defthmd s260-busy-reference-row
 (implies (and (equal (nth 0 i) 1) (equal (nth 1 i) rx) (equal (nth 2 i) 0) (equal (nth 3 i) 1) (equal (nth 4 i) done)
               (bitp done) (not (acl2::tp-get :tx s)) (not (s14-clear-frame-p (s260-nonrunning-frame s))))
    (equal (s260-reference-dispatch-row (s260-nonrunning-view s) i w) (list (list 0 0 0 done) (and (eql done 1) (list 129 w)))))
 :hints (("Goal" :cases ((eql done 1)) :use (s260-running-parser-projection
       (:instance s260-busy-actions-without-clear (length (nth 5 i)) (frame (s260-nonrunning-frame s))))
    :in-theory (union-theories '(s260-reference-dispatch-row s260-reply-row s260-run-nth-cons (:e zp) (:e binary-+) (:e equal) (:e eql) (:e nth)) (theory 'minimal-theory)))))
(defthmd s260-actual-running-row-signals
 (implies (and (bitp done) (equal (s260-pin "rst_n" pre) 1)
    (equal (s260-actual-dispatch-row pre) (list (list 0 0 0 done) (and (eql done 1) (list 129 w)))))
   (and (equal (s260-pin "clear" pre) 0) (equal (s260-pin "append_ok" pre) 0) (equal (s260-pin "start" pre) 0)
        (equal (s260-pin "respond" pre) done) (implies (eql done 1) (equal (s260-measured-response pre) (list 1 1 129 w)))))
 :hints (("Goal" :cases ((eql done 1)) :use (s260-measured-command-fields)
   :in-theory (union-theories '(s260-actual-dispatch-row s260-reply-row s260-run-nth-cons cons-equal (:e eql) (:e equal) (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-compute-parser-and-dispatch
 (b* ((p (list 1 rx)) ((mv next pre &) (s260-service-rise prior p fixed)) (w (s260-pin "winner" pre)))
  (implies (and (bitp rx) (bitp done) (equal (s260-pin "busy" pre) 1) (equal (s260-pin "done" pre) done) (implies (eql done 1) (unsigned-byte-p 9 w))
        (unsigned-byte-p 8 (s260-pin "length" pre)) (s260-matched-serial-state prior fixed s g)
        (not (acl2::tp-get :tx s)) (not (s14-clear-frame-p (s260-nonrunning-frame s))))
    (and (equal (s260-pin "clear" pre) 0) (equal (s260-pin "append_ok" pre) 0) (equal (s260-pin "start" pre) 0) (equal (s260-pin "respond" pre) done)
         (implies (eql done 1) (equal (s260-measured-response pre) (list 1 1 129 w)))
         (s14-frontp (s260-saved-front next fixed)) (equal (s14-front-view (s260-saved-front next fixed)) (s260-running-serial-view rx s done)))))
 :hints (("Goal" :do-not '(preprocess) :do-not-induct t
    :use (s260-compute-service-inputs (:instance s260-aligned-parser-next-view (pins (list 1 rx))) (:instance s260-command-sample-released-record (pins (list 1 rx)))
       (:instance s260-running-parser-projection (i (s260-front-input (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
       (:instance s260-busy-reference-row (i (s260-front-input (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))) (w (s260-pin "winner" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
       (:instance s260-actual-running-row-signals (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (w (s260-pin "winner" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
       (:instance s260-rst-pin-follows-input (pins (list 1 rx))))
    :in-theory (union-theories '(s260-matched-serial-state s260-command-sample-p (:e bitp) (:e equal) (:e eql) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-winner-reply-starts-on-the-physical-uart
 (b* ((p (list 1 rx)) ((mv next & post) (s260-instrumented-rise prior p fixed))
      (row (s260-measured-response (mv-nth 1 (s260-service-rise prior p fixed))))
      (gn (s260-next-command-ghost prior rx fixed g)) (answer (list (acl2::tp-frame 90 129 winner) 0)))
  (implies (and (bitp rx) (unsigned-byte-p 9 winner) (s14-ghost-agrees (s260-saved-transmitter prior fixed) g)
                (not (s14-ghost-view g)) (equal row (list 1 1 129 winner)))
    (and (s14-ghost-agrees (s260-saved-transmitter next fixed) gn) (equal (s14-ghost-view gn) answer)
         (equal (s260-pin "uart_tx" post) (acl2::tp-tx-pin answer)))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-response-step-on-source (pins (list 1 rx)))
         (:instance s260-v2-response-advance (s (s260-saved-transmitter prior fixed)) (row (list 1 1 129 winner))))
    :in-theory (union-theories '(s260-next-command-ghost s260-same-service-state s260-same-command-contact (:e s260-original-name-p)
       (:e bitp) s260-admissible-response-p s260-reference-response (:e unsigned-byte-p) (:e eql) car-cons cdr-cons) (theory 'minimal-theory)))))
(defund s260-next-compute-uart-ghost (prior rx fixed g done)
 (if (eql done 1) (s260-next-command-ghost prior rx fixed g) nil))
(defthmd s260-compute-uart-when-not-done
 (b* ((p (list 1 rx)) ((mv next pre post) (s260-instrumented-rise prior p fixed)))
  (implies (and (bitp rx) (s260-matched-serial-state prior fixed s g) (not (acl2::tp-get :tx s)) (equal (s260-pin "respond" pre) 0))
     (and (s14-ghost-agrees (s260-saved-transmitter next fixed) nil) (equal (s260-pin "uart_tx" post) 1))))
 :hints (("Goal" :use (s260-released-idle-uart-without-request (:instance s260-empty-serializer-view-is-idle (s (s260-saved-transmitter prior fixed))))
     :in-theory (union-theories '(s260-matched-serial-state s14-ghost-agrees (:e s14-ghost-valid)) (theory 'minimal-theory)))))
(defthmd s260-uart-running-controls
 (b* ((p (list 1 rx)) ((mv next pre post) (s260-instrumented-rise prior p fixed))
      (winner (s260-pin "winner" pre)) (gn (s260-next-compute-uart-ghost prior rx fixed g done))
      (answer (and (eql done 1) (list (acl2::tp-frame 90 129 winner) 0))))
  (implies (and (bitp rx) (bitp done) (equal (s260-pin "busy" pre) 1) (equal (s260-pin "done" pre) done)
       (implies (eql done 1) (unsigned-byte-p 9 winner)) (unsigned-byte-p 8 (s260-pin "length" pre))
       (s260-matched-serial-state prior fixed s g) (not (acl2::tp-get :tx s)) (not (s14-clear-frame-p (s260-nonrunning-frame s))))
    (and (equal (s260-pin "clear" pre) 0) (equal (s260-pin "append_ok" pre) 0) (equal (s260-pin "start" pre) 0)
      (equal (s260-pin "respond" pre) done) (s14-frontp (s260-saved-front next fixed))
      (equal (s14-front-view (s260-saved-front next fixed)) (s260-running-serial-view rx s done))
      (s14-ghost-agrees (s260-saved-transmitter next fixed) gn) (equal (s14-ghost-view gn) answer)
      (equal (s260-pin "uart_tx" post) (acl2::tp-tx-pin answer)))))
 :hints (("Goal" :do-not '(preprocess) :cases ((equal done 1)) :use (s260-compute-parser-and-dispatch s260-compute-uart-when-not-done
       (:instance s260-winner-reply-starts-on-the-physical-uart (winner (s260-pin "winner" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))))
    :in-theory (union-theories '(s260-same-command-contact (:e s260-original-name-p) s260-same-service-state s260-next-compute-uart-ghost
             s260-matched-serial-state bitp (:e s14-ghost-view) (:e acl2::tp-tx-pin) (:e eql) (:e equal)) (theory 'minimal-theory)))))
(defthm stories260k-rtl-running-parser-and-uart-follow-the-service-through-the-completion-reply
 (b* ((p (list 1 rx)) ((mv ref & commit) (acl2::tp-cycle p edge rom s))
      ((mv next pre post) (s260-instrumented-rise prior p fixed)) (done (if commit 1 0))
      (gn (s260-next-compute-uart-ghost prior rx fixed g done)))
  (implies (and (bitp rx) (acl2::tp-get :plan s) (not (acl2::tp-get :tx s)) (not (s14-clear-frame-p (s260-nonrunning-frame s)))
         (s260-matched-serial-state prior fixed s g) (equal (s260-pin "busy" pre) 1) (unsigned-byte-p 8 (s260-pin "length" pre))
         (equal (s260-pin "done" pre) done) (implies commit (and (unsigned-byte-p 9 (cadr commit)) (equal (s260-pin "winner" pre) (cadr commit)))))
     (and (s260-matched-serial-state next fixed ref gn) (equal (s260-pin "uart_tx" post) (acl2::tp-tx-pin (acl2::tp-get :tx ref)))
          (equal (s260-pin "clear" pre) 0) (equal (s260-pin "append_ok" pre) 0)
          (equal (s260-pin "start" pre) 0) (equal (s260-pin "respond" pre) done))))
 :hints (("Goal" :do-not '(preprocess) :cases ((mv-nth 2 (acl2::tp-cycle (list 1 rx) edge rom s)))
    :use (s260-reference-running-serial-fields
      (:instance s260-uart-running-controls (done (if (mv-nth 2 (acl2::tp-cycle (list 1 rx) edge rom s)) 1 0))))
    :in-theory (union-theories '(s260-matched-serial-state (:e bitp) (:e eql) (:e equal)) (theory 'minimal-theory)))) :rule-classes nil)

(defthmd s260-reference-launch-serial-view
 (b* (((mv ref & &) (acl2::tp-cycle (list 1 rx) edge rom s)))
  (implies (and (not (acl2::tp-get :plan s)) (eql (nth 1 (s260-nonrunning-actions s)) 1))
   (equal (s260-nonrunning-view ref)
          (cadr (s14-ref-clear-step (s260-nonrunning-view s) (s260-nonrunning-inputs rx s))))))
 :hints (("Goal" :use (s260-nonrunning-facts-at-launch (:instance s260-returned-frame-empties-prefix (byte (nth 6 (acl2::tp-get :rx s))) (partial (acl2::tp-get :partial s)))) :cases ((acl2::tp-get :tx s) (car (acl2::tp-packet (nth 6 (acl2::tp-get :rx s)) (acl2::tp-get :partial s))))
     :in-theory (union-theories '(s260-reference-coordinate nfix (:e nfix) (:e integerp) (:e <) (:e unary--) commutativity-of-+ unicity-of-0 fix (:type-prescription len) s260-tape-after-command s260-legal-frame-kind s260-nonrunning-view s260-nonrunning-inputs s260-nonrunning-frame
            s260-nonrunning-actions s260-nonrunning-effects s260-nonrunning-reply s260-command-next-length
            s260-reference-actions s260-reference-reply-kind s260-packet-kind-p s14-ref-clear-step
            acl2::tp-cycle acl2::tp-dispatch s260-reference-get-after-reply s260-reference-get-after-set
            s260-no-byte-keeps-prefix s260-packet-has-two-values s260-returned-frame-empties-prefix s260-append-length-and-shape (:e acl2::tp-get) (:e acl2::tp-token) (:e acl2::tp-kind)
            mv-nth nth (:e zp) (:e binary-+) (:e eql) eql (:e equal) (:e len) member-equal
            (:e cdr) (:e car) (:e member-equal) (:e endp) (:e atom) car-cons cdr-cons endp atom binary-append
            (:type-prescription len) len (:e not)) (theory 'minimal-theory))
       :do-not-induct t)))
(defthmd s260-matched-front-and-idle-uart-at-first-step
 (b* ((p (list 1 rx)) ((mv ref & &) (acl2::tp-cycle p edge rom s)) ((mv next & &) (s260-instrumented-rise prior p fixed)))
  (implies (and (bitp rx) (s260-command-invariant prior fixed s g) (eql (nth 1 (s260-nonrunning-actions s)) 1))
      (s260-matched-serial-state next fixed ref nil)))
 :hints (("Goal" :do-not '(preprocess) :use (s260-sampled-command-from-invariant s260-reference-launch-serial-view
            s260-reference-at-launch-is-quiet s260-tx-idle-at-first-launch)
   :in-theory (union-theories '(s260-same-service-state s260-matched-serial-state s260-command-invariant s14-ghost-agrees (:e s14-ghost-valid) (:e s14-ghost-view)) (theory 'minimal-theory)))))
(defthm stories260k-rtl-first-accepted-step-enters-with-matched-serial-state
 (b* ((fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (edge (1+ (len history)))
      (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
      ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) edge rom ref)))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                 (eql (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx))
        (s260-matched-serial-state launched fixed running nil)))
 :hints (("Goal" :use (s260-first-launch-context-from-reset
       (:instance s260-matched-front-and-idle-uart-at-first-step (s (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
        (prior (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))) (fixed (s260-source-configuration)) (edge (1+ (len history)))
        (g (s260-serializer-after-pins history (s260-post-reset-state powerup) (s260-source-configuration) nil))))
      :in-theory (theory 'minimal-theory))) :rule-classes nil)

(defund s260-running-core-contacts-p (p prior fixed edge rom s)
 (b* (((mv & pre &) (s260-instrumented-rise prior p fixed)) ((mv & & commit) (acl2::tp-cycle p edge rom s)))
   (and (equal p (list 1 (cadr p))) (bitp (cadr p)) (acl2::tp-get :plan s) (not (acl2::tp-get :tx s))
        (not (s14-clear-frame-p (s260-nonrunning-frame s)))
        (equal (s260-pin "busy" pre) 1) (unsigned-byte-p 8 (s260-pin "length" pre))
        (equal (s260-pin "done" pre) (if commit 1 0))
        (implies commit (and (unsigned-byte-p 9 (cadr commit)) (equal (s260-pin "winner" pre) (cadr commit)))))))
(defun s260-running-core-history-p (pins prior fixed edge rom s)
 (if (endp pins) t
   (b* ((p (car pins)) ((mv next & &) (s260-instrumented-rise prior p fixed)) ((mv ref & &) (acl2::tp-cycle p edge rom s)))
       (and (s260-running-core-contacts-p p prior fixed edge rom s) (s260-running-core-history-p (cdr pins) next fixed (1+ (nfix edge)) rom ref)))))
(defund s260-compute-ghost-on-edge (p prior fixed edge rom s g)
 (b* (((mv & & commit) (acl2::tp-cycle p edge rom s)))
     (s260-next-compute-uart-ghost prior (cadr p) fixed g (if commit 1 0))))
(defun s260-compute-ghost-after-pins (pins prior fixed edge rom s g)
 (if (endp pins) g
   (b* ((p (car pins)) ((mv next & &) (s260-instrumented-rise prior p fixed)) ((mv ref & &) (acl2::tp-cycle p edge rom s)))
      (s260-compute-ghost-after-pins (cdr pins) next fixed (1+ (nfix edge)) rom ref (s260-compute-ghost-on-edge p prior fixed edge rom s g)))))
(defthmd s260-running-record-on-one-edge
 (b* (((mv next pre post) (s260-instrumented-rise prior p fixed)) ((mv ref & &) (acl2::tp-cycle p edge rom s))
      ((mv record &) (s260-observe-source-edge pre post edge owner)))
   (implies (and (s260-running-core-contacts-p p prior fixed edge rom s) (s260-matched-serial-state prior fixed s g))
      (and (s260-matched-serial-state next fixed ref (s260-compute-ghost-on-edge p prior fixed edge rom s g))
           (equal (car record) (list (cons :uart-tx (acl2::tp-tx-pin (acl2::tp-get :tx ref))))))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance stories260k-rtl-running-parser-and-uart-follow-the-service-through-the-completion-reply (rx (cadr p)))
      (:instance s260-observed-record-reports-physical-tx (ghost owner) (pre (mv-nth 1 (s260-instrumented-rise prior p fixed))) (post (mv-nth 2 (s260-instrumented-rise prior p fixed))))
      (:instance s260-v2-pin-is-binary (tx (acl2::tp-get :tx (mv-nth 0 (acl2::tp-cycle p edge rom s))))))
     :in-theory (union-theories '(s260-running-core-contacts-p s260-compute-ghost-on-edge s260-binary-pin-word-is-itself) (theory 'minimal-theory)))))
(defun s260-compute-serial-induction (pins prior fixed edge rom s g owner)
 (if (endp pins) (list prior fixed edge rom s g owner)
   (b* ((p (car pins)) ((mv next pre post) (s260-instrumented-rise prior p fixed)) ((mv ref & &) (acl2::tp-cycle p edge rom s))
        ((mv & new-owner) (s260-observe-source-edge pre post edge owner)))
     (s260-compute-serial-induction (cdr pins) next fixed (1+ (nfix edge)) rom ref (s260-compute-ghost-on-edge p prior fixed edge rom s g) new-owner))))
(defthm stories260k-rtl-running-uart-history-needs-only-the-core-completion-and-winner-interface
 (b* ((after (s260-state-after-pins pins prior fixed)) (ref (s260-reference-after-pins pins edge rom s))
      (gn (s260-compute-ghost-after-pins pins prior fixed edge rom s g)) (records (s260-observed-trace pins prior fixed edge owner)))
  (implies (and (natp edge) (s260-matched-serial-state prior fixed s g) (s260-running-core-history-p pins prior fixed edge rom s))
    (and (s260-matched-serial-state after fixed ref gn) (equal (s260-record-tx-pins records) (s260-reference-tx-pins pins edge rom s)))))
 :hints (("Goal" :induct (s260-compute-serial-induction pins prior fixed edge rom s g owner)
       :in-theory (union-theories '(s260-compute-serial-induction s260-running-core-history-p s260-state-after-pins s260-reference-after-pins
         s260-compute-ghost-after-pins s260-observed-trace s260-record-tx-pins s260-reference-tx-pins endp atom car-cons cdr-cons)
            (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance s260-running-record-on-one-edge (p (car pins))))
    :expand ((s260-compute-ghost-after-pins pins prior fixed edge rom s g) (s260-running-core-history-p pins prior fixed edge rom s)
      (s260-state-after-pins pins prior fixed) (s260-reference-after-pins pins edge rom s) (s260-observed-trace pins prior fixed edge owner)
      (s260-reference-tx-pins pins edge rom s) (:free (a b) (s260-record-tx-pins (cons a b))))
    :in-theory (union-theories '(natp nfix endp atom car-cons cdr-cons) (theory 'minimal-theory)))) :rule-classes nil)
