(in-package "SV")

(include-book "source-step-schedule" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(defthmd s260-reference-at-launch-is-quiet
 (b* (((mv ref effects commit) (acl2::tp-cycle (list 1 rx) edge rom s)))
   (implies (and (not (acl2::tp-get :plan s)) (eql (nth 1 (s260-nonrunning-actions s)) 1))
     (and (not (acl2::tp-get :tx ref)) (not (acl2::tp-get :tx s)) (not effects) (not commit)
          (equal (acl2::tp-get :owner ref) edge))))
 :hints (("Goal" :cases ((acl2::tp-get :tx s) (car (acl2::tp-packet (nth 6 (acl2::tp-get :rx s)) (acl2::tp-get :partial s))))
     :in-theory (union-theories '(s260-reference-coordinate nfix (:e nfix) (:e integerp) (:e <) (:e unary--) commutativity-of-+ unicity-of-0 fix (:type-prescription len) s260-tape-after-command s260-legal-frame-kind s260-nonrunning-view s260-nonrunning-inputs s260-nonrunning-frame
            s260-nonrunning-actions s260-nonrunning-effects s260-nonrunning-reply s260-command-next-length
            s260-reference-actions s260-reference-reply-kind s260-packet-kind-p s14-ref-clear-step
            acl2::tp-cycle acl2::tp-dispatch s260-reference-get-after-reply s260-reference-get-after-set
            s260-no-byte-keeps-prefix s260-packet-has-two-values s260-returned-frame-empties-prefix s260-append-length-and-shape (:e acl2::tp-get) (:e acl2::tp-token) (:e acl2::tp-kind)
            mv-nth nth (:e zp) (:e binary-+) (:e eql) eql (:e equal) (:e len) member-equal
            (:e cdr) (:e car) (:e member-equal) (:e endp) (:e atom) car-cons cdr-cons endp atom binary-append
            (:type-prescription len) len (:e not)) (theory 'minimal-theory))
       :do-not-induct t)))
(defthm s260-pair-by-length
 (implies (and (true-listp r) (equal (len r) 2))
          (equal (list (car r) (cadr r)) r))
 :hints (("Goal" :expand ((len r) (len (cdr r)) (len (cddr r)) (true-listp r) (true-listp (cdr r)) (true-listp (cddr r)))) ) :rule-classes nil)
(defthmd s260-launch-edge-consumes-one-v2-record
 (b* ((p (list 1 rx)) ((mv & pre post) (s260-instrumented-rise prior p fixed))
      ((mv record &) (s260-observe-source-edge pre post edge ghost)) ((mv ref & &) (acl2::tp-cycle p edge rom s)))
   (implies (and (bitp rx) (s260-command-invariant prior fixed s g) (eql (nth 1 (s260-nonrunning-actions s)) 1))
     (and (equal record '(((:uart-tx . 1)) nil))
          (equal (acl2::tp-v2-matches (cons p rest) (cons record records) edge rom s)
                 (acl2::tp-v2-matches rest records (1+ edge) rom ref)))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-pair-by-length (r (mv-nth 0 (s260-observe-source-edge (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)) (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)) edge ghost)))) s260-command-effects-and-length-on-source s260-tx-after-command
         s260-nonrunning-facts-at-launch s260-reference-at-launch-is-quiet
         (:instance s260-observed-record-reports-physical-tx (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
                     (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))))
    :expand ((:free (r rs) (acl2::tp-v2-matches (cons (list 1 rx) rest) (cons r rs) edge rom s)))
    :in-theory (union-theories '(s260-command-invariant s260-reply-after-command s260-nonrunning-effects (:e binary-append)
                (:e s260-pin-word) (:e acl2::tp-tx-pin) (:e acl2::tp-v2-effects-okp) car-cons cdr-cons endp atom (:e consp)
                (:e equal) (:e len) (:e true-listp) (:e car) (:e cdr)) (theory 'minimal-theory)))))

(defthmd s260-busy-alias-after-evaluation
 (equal (s260-pin "busy" (svex-alist-eval (s260-instrumented-ports) env))
        (s260-pin '("core" . "busy") (svex-alist-eval (s260-instrumented-ports) env)))
 :hints (("Goal" :in-theory (union-theories '(s260-pin svex-env-lookup-of-svex-alist-eval (:e svar) (:e svex-lookup)
           (:e s260-instrumented-ports)) (theory 'minimal-theory)))))
(defthmd s260-cursor-busy-pin
 (equal (car (s260-port-values (s260-cursor-outputs t) pre)) (s260-pin '("core" . "busy") pre))
 :hints (("Goal" :in-theory (union-theories '(s260-port-values s260-pin (:e s260-cursor-outputs) (:e car) (:e cdr)
           (:e consp) endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-busy-alias-after-instrumented-rise
 (let ((post (mv-nth 2 (s260-instrumented-rise prior pins fixed))))
   (equal (s260-pin "busy" post) (s260-pin '("core" . "busy") post)))
 :hints (("Goal" :in-theory (union-theories '(s260-instrumented-rise s260-busy-alias-after-evaluation mv-nth (:e zp) (:e binary-+) (:e eql)
            car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-cursor-on-both-measurements
 (equal (s260-port-values (s260-cursor-outputs t) (mv-nth 2 (s260-instrumented-rise prior pins fixed)))
        (s260-port-values (s260-cursor-outputs t) (mv-nth 2 (s260-service-rise prior pins fixed))))
 :hints (("Goal" :use ((:instance s260-original-groups-on-both-edges (paths (s260-cursor-outputs t))))
     :in-theory (union-theories '((:e s260-cursor-outputs) (:e s260-projected-paths-known-p) (:e s260-machine) (:e car) (:e cdr)) (theory 'minimal-theory)))))
(defthmd s260-measured-busy-after-rise
 (b* (((mv next & post) (s260-instrumented-rise prior pins fixed)))
   (equal (s260-pin "busy" post) (car (s260-saved-cursor next fixed))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-carry-source-cursor s260-cursor-on-both-measurements s260-busy-alias-after-instrumented-rise
               (:instance s260-cursor-busy-pin (pre (mv-nth 2 (s260-instrumented-rise prior pins fixed)))))
     :in-theory (union-theories '(s260-same-service-state) (theory 'minimal-theory)))))
(defthmd s260-observer-adopts-launch-edge
 (implies (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0) (equal (s260-pin "done" pre) 0)
               (equal (s260-pin "busy" pre) 0) (equal (s260-pin "busy" post) 1))
     (equal (mv-nth 1 (s260-observe-source-edge pre post edge ghost)) (list edge nil)))
 :hints (("Goal" :in-theory (union-theories '(s260-observe-source-edge mv-nth (:e eql) (:e binary-+) (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-physical-owner-at-first-launch
 (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
   (implies (and (bitp rx) (s260-command-invariant prior fixed s g) (s260-binding-agrees-p (s260-before-fetch-zeros) prior)
                 (eql (nth 1 (s260-nonrunning-actions s)) 1))
      (equal (mv-nth 1 (s260-observe-source-edge pre post edge ghost)) (list edge nil))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-first-launch-loads-complete-cursor
       (:instance s260-measured-busy-after-rise (pins (list 1 rx))) s260-parked-base-fields s260-parked-physical-command
       s260-nonrunning-facts-at-launch
       (:instance s260-observer-adopts-launch-edge (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
                  (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))))
     :in-theory (union-theories '(s260-same-command-contact (:e s260-original-name-p) car-cons cdr-cons) (theory 'minimal-theory)))))

; Carry the observed owner and previously read words into the suffix.
; This is the same transition used to produce each record of the RTL trace.
(defun s260-observer-after-pins (pins prior fixed edge ghost)
  (if (endp pins) ghost
    (b* (((mv next pre post) (s260-instrumented-rise prior (car pins) fixed))
         ((mv & owner) (s260-observe-source-edge pre post edge ghost)))
       (s260-observer-after-pins (cdr pins) next fixed (1+ (nfix edge)) owner))))
(defthmd s260-advance-prefix-edge
 (implies (and (natp edge) (natp n))
    (and (natp (1+ edge)) (equal (+ edge (1+ n)) (+ (1+ edge) n)) (equal (+ edge 0) edge))))
(defthmd s260-nonrunning-v2-prefix-with-arbitrary-suffix
 (b* ((seq (append pins suffix)) (at (+ edge (len pins)))
      (state1 (s260-state-after-pins pins prior fixed)) (ref (s260-reference-after-pins pins edge rom s))
      (owner (s260-observer-after-pins pins prior fixed edge ghost)))
   (implies (and (acl2::tp-pins-p pins) (s260-before-accepted-step-p pins edge rom s) (natp edge) (s260-command-invariant prior fixed s g))
      (equal (acl2::tp-v2-matches seq (s260-observed-trace seq prior fixed edge ghost) edge rom s)
             (acl2::tp-v2-matches suffix (s260-observed-trace suffix state1 fixed at owner) at rom ref))))
 :hints (("Goal" :induct (s260-induct-before-step pins prior fixed edge rom s ghost g)
       :in-theory (union-theories '(s260-induct-before-step s260-before-accepted-step-p acl2::tp-pins-p s260-observer-after-pins
           s260-state-after-pins s260-reference-after-pins binary-append len endp atom car-cons cdr-cons) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use ((:instance s260-command-at-binary-pin (p (car pins)) (rest (append (cdr pins) suffix))
             (records (s260-observed-trace (append (cdr pins) suffix) (mv-nth 0 (s260-instrumented-rise prior (car pins) fixed))
                fixed (1+ (nfix edge)) (mv-nth 1 (s260-observe-source-edge (mv-nth 1 (s260-instrumented-rise prior (car pins) fixed))
                   (mv-nth 2 (s260-instrumented-rise prior (car pins) fixed)) edge ghost))))))
      :expand ((s260-before-accepted-step-p pins edge rom s) (acl2::tp-pins-p pins) (append pins suffix)
               (s260-observer-after-pins pins prior fixed edge ghost) (s260-reference-after-pins pins edge rom s)
               (s260-state-after-pins pins prior fixed) (len pins)
               (:free (rst rx xs prior fixed edge ghost) (s260-observed-trace (cons (cons rst rx) xs) prior fixed edge ghost))
               (:free (p xs prior fixed edge ghost) (s260-observed-trace (cons p xs) prior fixed edge ghost)))
      :in-theory (union-theories '(s260-advance-prefix-edge nfix (:type-prescription len) natp endp atom car-cons cdr-cons
               (:e consp) acl2::associativity-of-+) (theory 'minimal-theory)))
    ("Subgoal *1/1" :use ((:instance s260-advance-prefix-edge (n 0))) :expand ((s260-observer-after-pins pins prior fixed edge ghost) (s260-reference-after-pins pins edge rom s)
           (s260-state-after-pins pins prior fixed) (append pins suffix) (len pins))
       :in-theory (union-theories '(s260-observer-after-pins s260-reference-after-pins s260-state-after-pins s260-advance-prefix-edge endp atom natp unicity-of-0 fix (:e natp) (:e integerp) (:e <) commutativity-of-+) (theory 'minimal-theory)))))

(defthmd s260-trace-after-compulsory-reset
 (equal (s260-observed-from-reset h powerup)
   (cons '(((:uart-tx . 1)) ((:reset))) (s260-observed-trace h (s260-post-reset-state powerup) (s260-source-configuration) 1 nil)))
 :hints (("Goal" :use ((:instance stories260k-rtl-every-reset-edge-produces-exactly-the-v2-reset-record-and-clears-the-owner
       (prior (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup)) (rx 1) (fixed (s260-source-configuration)) (edge 0) (ghost nil)))
    :expand ((:free (prior fixed) (s260-observed-trace (cons '(0 1) h) prior fixed 0 nil)))
    :in-theory (union-theories '(s260-observed-from-reset s260-post-reset-state mv-nth (:e zp) (:e nfix) (:e binary-+) (:e natp)
                 endp atom car-cons cdr-cons (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory)))))
(defthmd s260-reset-establishes-command-invariant
 (s260-command-invariant (s260-post-reset-state powerup) (s260-source-configuration) (acl2::tp-reset) nil)
 :hints (("Goal" :use ((:instance s260-reset-command-invariant (prior (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup)) (rx 1) (fixed (s260-source-configuration))))
      :in-theory (union-theories '(s260-post-reset-state (:e bitp)) (theory 'minimal-theory)))))
(defthmd s260-launch-trace-with-any-suffix
 (b* ((p (list 1 rx)) ((mv launched & &) (s260-instrumented-rise prior p fixed))
      ((mv ref & &) (acl2::tp-cycle p edge rom s)) (seq (cons p suffix)))
   (implies (and (bitp rx) (natp edge) (s260-command-invariant prior fixed s g) (s260-binding-agrees-p (s260-before-fetch-zeros) prior)
                 (eql (nth 1 (s260-nonrunning-actions s)) 1))
     (equal (acl2::tp-v2-matches seq (s260-observed-trace seq prior fixed edge ghost) edge rom s)
            (acl2::tp-v2-matches suffix (s260-observed-trace suffix launched fixed (1+ edge) (list edge nil)) (1+ edge) rom ref))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-physical-owner-at-first-launch
           (:instance s260-launch-edge-consumes-one-v2-record (rest suffix)
                      (records (s260-observed-trace suffix (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) fixed)) fixed (1+ edge) (list edge nil)))))
     :expand ((s260-observed-trace (cons (list 1 rx) suffix) prior fixed edge ghost))
     :in-theory (union-theories '(nfix natp (:e consp) endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm stories260k-rtl-v2-after-the-first-accepted-step-continues-with-its-physical-owner
 (b* ((fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (edge (1+ (len history)))
      (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
      ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
      ((mv next & &) (acl2::tp-cycle (list 1 rx) edge rom ref))
      (seq (append history (cons (list 1 rx) suffix))) (records (s260-observed-from-reset seq powerup)))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                 (eql (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx))
     (and (equal (car records) '(((:uart-tx . 1)) ((:reset))))
          (equal (acl2::tp-v2-matches seq (cdr records) 1 rom (acl2::tp-reset))
                 (acl2::tp-v2-matches suffix (s260-observed-trace suffix launched fixed (1+ edge) (list edge nil)) (1+ edge) rom next)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-reset-establishes-command-invariant s260-first-launch-context-from-reset
       (:instance s260-nonrunning-v2-prefix-with-arbitrary-suffix (pins history) (suffix (cons (list 1 rx) suffix))
           (prior (s260-post-reset-state powerup)) (fixed (s260-source-configuration)) (edge 1) (ghost nil) (s (acl2::tp-reset)) (g nil))
       (:instance s260-launch-trace-with-any-suffix (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (prior (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))) (fixed (s260-source-configuration)) (edge (1+ (len history))) (g (s260-serializer-after-pins history (s260-post-reset-state powerup) (s260-source-configuration) nil)) (ghost (s260-observer-after-pins history (s260-post-reset-state powerup) (s260-source-configuration) 1 nil))))
      :in-theory (union-theories '(s260-trace-after-compulsory-reset natp (:type-prescription len) (:e integerp) (:e natp)
                (:e <) car-cons cdr-cons) (theory 'minimal-theory)))) :rule-classes nil)
(defthm stories260k-rtl-command-history-through-the-first-accepted-step-satisfies-v2
 (b* ((ref (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (seq (append history (list (list 1 rx)))) (records (s260-observed-from-reset seq powerup)))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                 (eql (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx))
     (and (equal (car records) '(((:uart-tx . 1)) ((:reset)))) (acl2::tp-v2-matches seq (cdr records) 1 rom (acl2::tp-reset)))))
 :hints (("Goal" :use ((:instance stories260k-rtl-v2-after-the-first-accepted-step-continues-with-its-physical-owner (suffix nil)))
       :in-theory (union-theories '(s260-observed-trace s260-v2-empty (:e endp) endp atom (:e consp))
                      (theory 'minimal-theory)))) :rule-classes nil)
