(in-package "SV")

(include-book "source-first-step-commit-cache" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-first-step-reply-effects" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

; Relate the three measured idle signals to the saved state keys.

(defthmd s260-high-phase-busy-ports-are-the-three-parked-state-keys
  (b* ((table (s260-instrumented-ports)) (next (car (s260-machine)))
       (paths (s260-reply-busy-paths)) (keys (strip-cars (s260-parked-bits))))
    (and (s260-projected-paths-known-p paths table)
         (s260-key-list-known keys next)
         (equal (s260-reply-quiet-expressions paths t)
                (s260-parked-next-exprs (s260-parked-bits) next '(("clk" . 0) ("rst_n" . 1))))))
  :hints (("Goal" :in-theory (union-theories '((:e s260-instrumented-ports) (:e s260-machine)
                   (:e s260-reply-busy-paths) (:e s260-parked-bits) (:e strip-cars)
                   (:e s260-projected-paths-known-p) (:e s260-key-list-known)
                   (:e s260-reply-quiet-expressions) (:e s260-parked-next-exprs)
                   (:e car) (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-equal-specialized-successors-denote-equal-high-phase-values
  (b* ((lo (s260-driving-env prior 0 1 rx fixed))
       (hi (s260-driving-env (svex-alist-eval next lo) 1 1 rx fixed))
       (bindings '(("clk" . 0) ("rst_n" . 1)))
       (a (s260-specialize-expressions (s260-raised-expressions xs next) bindings))
       (b (s260-specialize-expressions (s260-raised-expressions ys next) bindings)))
    (implies (and (4vec-p rx) (equal a b) (s260-binding-agrees-p bindings lo))
             (equal (svexlist-eval xs hi) (svexlist-eval ys hi))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-specialized-expressions-denote (xs (s260-raised-expressions xs next))
                   (bindings '(("clk" . 0) ("rst_n" . 1))) (env (s260-driving-env prior 0 1 rx fixed)))
                 (:instance s260-specialized-expressions-denote (xs (s260-raised-expressions ys next))
                   (bindings '(("clk" . 0) ("rst_n" . 1))) (env (s260-driving-env prior 0 1 rx fixed))))
           :in-theory (union-theories '(s260-raised-expressions-denote (:e 4vec-p)) (theory 'minimal-theory)))))

(defthmd s260-high-phase-busy-ports-report-the-saved-parked-state-keys
  (b* (((mv next & post) (s260-instrumented-rise prior (list 1 rx) fixed)))
    (implies (bitp rx)
             (equal (s260-port-values (s260-reply-busy-paths) post)
                    (s260-key-values (strip-cars (s260-parked-bits)) next))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-high-phase-busy-ports-are-the-three-parked-state-keys
                 (:instance s260-driving-released-low-clock (before prior))
                 (:instance s260-equal-specialized-successors-denote-equal-high-phase-values
                   (next (car (s260-machine)))
                   (xs (s260-port-rhses (s260-reply-busy-paths) (s260-instrumented-ports)))
                   (ys (s260-key-rhses (strip-cars (s260-parked-bits)) (car (s260-machine))))))
           :in-theory (union-theories '(s260-instrumented-rise s260-reply-quiet-expressions s260-parked-next-exprs
                 s260-raised-expressions-denote s260-specialized-expressions-denote
                 s260-key-rhses-denote s260-projected-expressions-denote s260-bit-pins-are-four-state
                 mv-nth (:e zp) (:e 4vec-p) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-an-idle-core-and-engines-after-a-clock-establish-parked-keys
  (b* (((mv next & &) (s260-instrumented-rise prior (list 1 rx) fixed)))
    (implies (and (bitp rx) (equal (car (s260-saved-cursor next fixed)) 0)
                  (s260-reply-engines-idle-p next fixed))
             (s260-binding-agrees-p (s260-parked-bits) next)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-released-edge-samples-the-saved-busy-and-sending-bits
                 (:instance s260-live-unit-busy-on-each-side (engine :root))
                 (:instance s260-live-unit-busy-on-each-side (engine :divider))
                 s260-high-phase-busy-ports-report-the-saved-parked-state-keys
                 (:instance s260-parked-bits-when-zero (env (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) fixed)))))
           :in-theory (union-theories '(s260-reply-engines-idle-p s260-port-values s260-pin
                     s260-engine-pin s260-arithmetic-prefix (:e s260-reply-busy-paths)
                     (:e member-equal) (:e binary-append) (:e consp) (:e equal) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

; Extend the parked command invariant to a populated cache.

; The tape can grow to 129 at completion of a STEP launched with 128 inputs.
(defund s260-command-state-with-cache-p (prior fixed s g)
  (and (s260-binding-agrees-p (s260-parked-bits) prior)
       (s14-frontp (s260-saved-front prior fixed))
       (equal (s14-front-view (s260-saved-front prior fixed)) (s260-nonrunning-view s))
       (s14-ghost-agrees (s260-saved-transmitter prior fixed) g)
       (equal (s14-ghost-view g) (acl2::tp-get :tx s))
       (equal (s260-saved-table prior fixed)
              (list (len (acl2::tp-get :tape s)) (nfix (acl2::tp-get :cached s))))
       (<= (len (acl2::tp-get :tape s)) 129)
       (<= (nfix (acl2::tp-get :cached s)) (len (acl2::tp-get :tape s)))
       (not (acl2::tp-get :plan s))))

(defund s260-command-next-cached (s)
  (if (equal (nth 2 (s260-nonrunning-actions s)) 1) 0 (nfix (acl2::tp-get :cached s))))

(defthmd s260-legal-idle-length-and-cache-are-eight-bits
  (implies (and (<= (len tape) 129) (<= (nfix cached) (len tape)))
           (and (unsigned-byte-p 8 (len tape))
                (unsigned-byte-p 8 (nfix cached))
                (equal (loghead 8 (1+ (len tape))) (1+ (len tape)))))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p nfix natp))))

(defthmd s260-parked-contacts-with-cache
 (let* ((pins (list 1 rx)) (pre (mv-nth 1 (s260-service-rise prior pins fixed))))
  (implies (and (bitp rx) (s260-command-state-with-cache-p prior fixed s g))
     (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "uart_rx" pre) rx)
          (equal (s260-pin "busy" pre) 0) (equal (s260-pin "done" pre) 0)
          (equal (s260-pin "length" pre) (len (acl2::tp-get :tape s))) (equal (s260-pin "cached" pre) (nfix (acl2::tp-get :cached s)))
          (equal (s260-pin "sending" pre) (if (acl2::tp-get :tx s) 1 0))
          (equal (s260-front-input pre) (s260-nonrunning-inputs rx s))
          (equal (s260-front-sample pre) (s260-saved-front prior fixed)))))
 :hints (("Goal" :cases ((acl2::tp-get :tx s))
      :use (s260-parked-work-is-silent
         (:instance s260-parked-work-port-zero (path "busy") (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
         (:instance s260-parked-work-port-zero (path "done") (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
         (:instance s260-actual-front-external-inputs (pins (list 1 rx)))
         (:instance s260-front-control-indices (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
         (:instance s260-carry-front (pins (list 1 rx))) (:instance s260-carry-transmitter (pins (list 1 rx))) (:instance s260-carry-table (pins (list 1 rx)))
         (:instance s260-reference-busy-iff-sending (s (s260-saved-transmitter prior fixed)))
         (:instance s260-byte-parser-fields-as-pins (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
         (:instance s260-byte-parser-fields-as-pins (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
      :in-theory (union-theories '(s260-command-state-with-cache-p s260-nonrunning-inputs
             s260-same-command-contact (:e s260-original-name-p) (:e s260-parked-work-port-p) (:e bitp) car-cons cdr-cons cons-equal)
               (theory 'minimal-theory)))))

(defthmd s260-idle-parser-inputs-typed-with-length-129
 (implies (and (bitp rx) (<= (len (acl2::tp-get :tape s)) 129))
      (s14-control-samplep (s260-nonrunning-inputs rx s)))
 :hints (("Goal" :in-theory (e/d (s14-control-samplep s260-nonrunning-inputs bitp unsigned-byte-p integer-range-p)
                          (acl2::tp-get)))))

(defthmd s260-idle-command-sample-permitted-with-length-129
 (implies (and (bitp rx) (<= (len (acl2::tp-get :tape s)) 129))
          (s260-command-sample-p (s260-nonrunning-inputs rx s) winner))
 :hints (("Goal" :use (s260-idle-parser-inputs-typed-with-length-129 s260-nonrunning-input-indices)
     :in-theory (union-theories '(s260-command-sample-p (:e eql)) (theory 'minimal-theory)))))

(defthmd s260-sampled-command-with-cache
 (b* ((pins (list 1 rx)) ((mv next pre &) (s260-service-rise prior pins fixed)) (a (s260-nonrunning-actions s))
     (frame (s260-nonrunning-frame s)))
   (implies (and (bitp rx) (s260-command-state-with-cache-p prior fixed s g))
    (and (s260-legal-frame-kind frame)
         (equal (s260-port-values (s260-serial-output-paths :dispatch) pre) a)
         (unsigned-byte-p 8 (s260-pin "kind" pre)) (equal (s260-pin "response_token" pre) 0)
         (unsigned-byte-p 8 (s260-pin "low_byte" pre)) (unsigned-byte-p 8 (s260-pin "high_byte" pre))
         (implies (eql (car a) 1) (equal (s260-command-tape-word pre) (acl2::tp-token frame)))
         (implies (eql (nth 3 a) 1) (equal (s260-pin "kind" pre) (s260-nonrunning-reply s)))
         (s14-frontp (s260-saved-front next fixed))
         (equal (s14-front-view (s260-saved-front next fixed))
               (cadr (s14-ref-clear-step (s260-nonrunning-view s) (s260-nonrunning-inputs rx s)))))))
 :hints (("Goal"
     :do-not '(preprocess) :do-not-induct t
     :use (s260-parked-contacts-with-cache
           (:instance s260-actual-service-byte-wires (pins (list 1 rx)))
           (:instance stories260k-rtl-serial-interface-is-the-uarts-parser-and-reply-machine (pins (list 1 rx)))
           (:instance s260-aligned-parser-next-view (pins (list 1 rx)))
           (:instance s260-decoded-frame-kind (s (s260-saved-front prior fixed)) (i (s260-nonrunning-inputs rx s)))
           (:instance s260-command-frame-at-nonrunning-inputs)
           (:instance s260-one-serial-group-holds (group :dispatch) (groups *s260-serial-groups*)
              (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (post (mv-nth 2 (s260-service-rise prior (list 1 rx) fixed))))
           (:instance s260-one-serial-group-holds (group :response) (groups *s260-serial-groups*)
              (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (post (mv-nth 2 (s260-service-rise prior (list 1 rx) fixed))))
           (:instance s260-service-dispatch-is-front-decode (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (post (mv-nth 2 (s260-service-rise prior (list 1 rx) fixed))))
           (:instance s260-metadata-under-parked-state (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (post (mv-nth 2 (s260-service-rise prior (list 1 rx) fixed))))
           (:instance s260-measured-command-fields (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
     :in-theory (union-theories '(s260-command-state-with-cache-p s260-nonrunning-actions s260-nonrunning-reply s260-idle-parser-inputs-typed-with-length-129
            s260-idle-command-sample-permitted-with-length-129 s260-nonrunning-input-indices s260-bit-pins-are-four-state (:e bitp) (:e 4vec-p)
            (:e member-equal) (:e eql) car-cons cdr-cons cons-equal) (theory 'minimal-theory)))))

(defthmd s260-physical-command-with-cache
 (b* ((pins (list 1 rx)) ((mv & pre &) (s260-instrumented-rise prior pins fixed)) (a (s260-nonrunning-actions s)))
    (implies (and (bitp rx) (s260-command-state-with-cache-p prior fixed s g))
      (and (s260-parked-table-inputs-p pre)
          (equal (s260-pin "append_ok" pre) (car a)) (equal (s260-pin "start" pre) (nth 1 a))
          (equal (s260-pin "clear" pre) (nth 2 a)) (equal (s260-pin "respond" pre) (nth 3 a))
          (equal (s260-pin "length" pre) (len (acl2::tp-get :tape s))) (equal (s260-pin "cached" pre) (nfix (acl2::tp-get :cached s)))
          (implies (eql (car a) 1) (equal (s260-command-tape-word pre) (acl2::tp-token (s260-nonrunning-frame s)))))))
 :hints (("Goal" :do-not '(preprocess) :do-not-induct t
      :use (s260-parked-contacts-with-cache s260-sampled-command-with-cache s260-command-bounds-and-enables
                 (:instance s260-legal-idle-length-and-cache-are-eight-bits (tape (acl2::tp-get :tape s)) (cached (acl2::tp-get :cached s)))
                 (:instance s260-command-strobes-by-position (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (a (s260-nonrunning-actions s))))
      :in-theory (union-theories '(s260-command-state-with-cache-p s260-parked-table-inputs-p s260-command-tape-word s260-same-command-contact
                 (:e s260-original-name-p) (:e unsigned-byte-p)) (theory 'minimal-theory)))))

(defthmd s260-physical-command-effects-and-counts-with-cache
 (b* (((mv next pre post) (s260-instrumented-rise prior (list 1 rx) fixed)) (a (s260-nonrunning-actions s)))
    (implies (and (bitp rx) (s260-command-state-with-cache-p prior fixed s g))
       (and (equal (s260-saved-table next fixed) (list (s260-command-next-length s) (s260-command-next-cached s)))
            (equal (cadr (mv-nth 0 (s260-observe-source-edge pre post edge ghost))) (s260-nonrunning-effects edge s))
            (implies (eql (nth 1 a) 0) (s260-binding-agrees-p (s260-parked-bits) next)))))
 :hints (("Goal" :do-not '(preprocess) :do-not-induct t
       :cases ((equal (car (s260-nonrunning-actions s)) 1) (equal (nth 2 (s260-nonrunning-actions s)) 1))
       :use (s260-physical-command-with-cache s260-command-bounds-and-enables s260-parked-table-result
             (:instance s260-carry-table (pins (list 1 rx))) (:instance s260-legal-idle-length-and-cache-are-eight-bits (tape (acl2::tp-get :tape s)) (cached (acl2::tp-get :cached s)))
             stories260k-rtl-before-start-only-clear-and-tape-write-can-produce-effects)
       :in-theory (union-theories '(s260-command-state-with-cache-p s260-nonrunning-effects s260-command-next-length s260-command-next-cached
            s260-effect-rows binary-append (:e eql) (:e equal) (:e endp) endp atom (:e car) (:e cdr)
            (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-measured-command-response-with-cache
 (b* ((pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (row (s260-measured-response pre)) (tx (acl2::tp-get :tx s)))
   (implies (and (bitp rx) (s260-command-state-with-cache-p prior fixed s g))
        (and (s260-admissible-response-p row tx) (equal (s260-reference-response tx row) (s260-reply-after-command s)))))
 :hints (("Goal" :do-not '(preprocess) :do-not-induct t
       :use (s260-parked-contacts-with-cache s260-sampled-command-with-cache s260-command-bounds-and-enables
                  (:instance s260-command-strobes-by-position (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (a (s260-nonrunning-actions s)))
                  (:instance s260-measured-command-fields (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
       :in-theory (union-theories '(s260-measured-command-fields s260-admissible-response-p s260-reference-response s260-reply-after-command
               (:e unsigned-byte-p) (:e eql) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-transmitter-after-command-with-cache
 (b* (((mv next & post) (s260-instrumented-rise prior (list 1 rx) fixed)) (gn (s260-next-command-ghost prior rx fixed g)))
    (implies (and (bitp rx) (s260-command-state-with-cache-p prior fixed s g))
       (and (s14-ghost-agrees (s260-saved-transmitter next fixed) gn) (equal (s14-ghost-view gn) (s260-reply-after-command s))
            (equal (s260-pin "uart_tx" post) (acl2::tp-tx-pin (s260-reply-after-command s))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-measured-command-response-with-cache
            (:instance s260-response-step-on-source (pins (list 1 rx)))
            (:instance s260-v2-response-advance (s (s260-saved-transmitter prior fixed))
                 (row (s260-measured-response (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))))
          :in-theory (union-theories '(s260-command-state-with-cache-p s260-next-command-ghost s260-same-service-state s260-same-command-contact
                (:e s260-original-name-p) (:e bitp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-bounded-command-next-length-through-129
 (implies (<= (len (acl2::tp-get :tape s)) 129)
    (and (natp (s260-command-next-length s)) (<= (s260-command-next-length s) 129)))
 :hints (("Goal" :in-theory (e/d (s260-command-next-length s260-nonrunning-actions s260-reference-actions) (s260-packet-kind-p s260-nonrunning-frame acl2::tp-get acl2::tp-token)))))

; Keep the invariant and match every V2 command record up to the next launch.

(defthmd s260-reference-command-maintains-cached-ram-unless-cleared
 (b* (((mv next & &) (acl2::tp-cycle (list 1 rx) edge rom s))
      (f (s260-nonrunning-frame s)) (a (s260-nonrunning-actions s)))
   (implies (and (not (acl2::tp-get :plan s)) (s260-legal-frame-kind f) (eql (nth 1 a) 0))
     (and (equal (nfix (acl2::tp-get :cached next)) (s260-command-next-cached s))
          (implies (not (equal (nth 2 a) 1))
                   (equal (acl2::tp-get :ram next) (acl2::tp-get :ram s))))))
 :hints (("Goal" :cases ((acl2::tp-get :tx s) (car (acl2::tp-packet (nth 6 (acl2::tp-get :rx s)) (acl2::tp-get :partial s))))
     :in-theory (union-theories '(s260-legal-frame-kind s260-nonrunning-view s260-nonrunning-inputs s260-nonrunning-frame
            s260-nonrunning-actions s260-command-next-cached (:e nfix)
            s260-reference-actions s260-reference-reply-kind s260-packet-kind-p s14-ref-clear-step
            acl2::tp-cycle acl2::tp-dispatch s260-reference-get-after-reply s260-reference-get-after-set
            s260-no-byte-keeps-prefix s260-packet-has-two-values s260-returned-frame-empties-prefix s260-append-length-and-shape (:e acl2::tp-get) (:e acl2::tp-token) (:e acl2::tp-kind)
            mv-nth nth (:e zp) (:e binary-+) (:e eql) eql (:e equal) (:e len) member-equal
            (:e cdr) (:e car) (:e member-equal) (:e endp) (:e atom) car-cons cdr-cons endp atom binary-append
            (:type-prescription len) len (:e not)) (theory 'minimal-theory))
       :do-not-induct t)))

(defthmd s260-reference-command-keeps-the-cached-count-within-the-next-tape
  (implies (<= (nfix (acl2::tp-get :cached s)) (len (acl2::tp-get :tape s)))
           (<= (s260-command-next-cached s) (s260-command-next-length s)))
  :hints (("Goal" :in-theory (e/d (s260-command-next-cached s260-command-next-length)
                                 (s260-nonrunning-actions acl2::tp-get nfix)))))

(defthmd s260-reset-establishes-the-command-state-with-cache
  (implies (bitp rx)
           (s260-command-state-with-cache-p (mv-nth 0 (s260-instrumented-rise prior (list 0 rx) fixed))
                                           fixed (acl2::tp-reset) nil))
  :hints (("Goal" :use (s260-reset-command-invariant)
           :in-theory (union-theories '(s260-command-state-with-cache-p s260-command-invariant
                 (:e acl2::tp-get) (:e acl2::tp-reset) (:e len) (:e <) (:e nfix) (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-observed-command-clock-with-cache
 (b* ((pins (list 1 rx)) ((mv next pre post) (s260-instrumented-rise prior pins fixed))
      ((mv ref effects commit) (acl2::tp-cycle pins edge rom s))
      (record (mv-nth 0 (s260-observe-source-edge pre post edge ghost))))
   (implies (and (bitp rx) (s260-command-state-with-cache-p prior fixed s g) (eql (nth 1 (s260-nonrunning-actions s)) 0))
     (and (s260-command-state-with-cache-p next fixed ref (s260-next-command-ghost prior rx fixed g)) (not commit)
          (true-listp record) (equal (len record) 2)
          (equal (car record) (list (cons :uart-tx (acl2::tp-tx-pin (acl2::tp-get :tx ref)))))
          (acl2::tp-v2-effects-okp effects (cadr record)))))
 :hints (("Goal" :do-not '(preprocess) :do-not-induct t
    :use (s260-command-bits-agree-with-reference-cycle
          s260-reference-command-maintains-cached-ram-unless-cleared s260-reference-command-keeps-the-cached-count-within-the-next-tape s260-sampled-command-with-cache
          s260-physical-command-effects-and-counts-with-cache s260-transmitter-after-command-with-cache s260-bounded-command-next-length-through-129
          s260-parked-effect-shape
          (:instance s260-observed-record-reports-physical-tx (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
                     (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))))
    :in-theory (union-theories '(s260-command-state-with-cache-p s260-reply-after-command s260-same-service-state
            s260-binary-pin-word-is-itself s260-v2-pin-is-binary s260-records-match-their-own-effects) (theory 'minimal-theory)))))

(defthmd s260-v2-command-cons-with-cache
 (b* ((p (list 1 rx)) ((mv & pre post) (s260-instrumented-rise prior p fixed))
      ((mv record &) (s260-observe-source-edge pre post edge ghost)) ((mv ref & &) (acl2::tp-cycle p edge rom s)))
   (implies (and (bitp rx) (s260-command-state-with-cache-p prior fixed s g) (eql (nth 1 (s260-nonrunning-actions s)) 0))
     (equal (acl2::tp-v2-matches (cons p rest) (cons record records) edge rom s)
            (acl2::tp-v2-matches rest records (1+ edge) rom ref))))
 :hints (("Goal" :use (s260-observed-command-clock-with-cache)
     :expand ((:free (r rs) (acl2::tp-v2-matches (cons (list 1 rx) rest) (cons r rs) edge rom s)))
     :in-theory (union-theories '(car-cons cdr-cons endp atom (:e consp)) (theory 'minimal-theory)))))

(defthmd s260-command-at-binary-pin-with-cache
 (b* (((mv next pre post) (s260-instrumented-rise prior p fixed)) ((mv record &) (s260-observe-source-edge pre post edge ghost))
      ((mv ref & &) (acl2::tp-cycle p edge rom s)))
   (implies (and (true-listp p) (equal (len p) 2) (bitp (car p)) (bitp (cadr p)) (s260-command-state-with-cache-p prior fixed s g)
                (or (not (eql (car p) 1)) (eql (nth 1 (s260-nonrunning-actions s)) 0)))
      (and (s260-command-state-with-cache-p next fixed ref (s260-ghost-after-command-pin p prior fixed g))
           (equal (acl2::tp-v2-matches (cons p rest) (cons record records) edge rom s)
                  (acl2::tp-v2-matches rest records (1+ edge) rom ref)))))
 :hints (("Goal" :cases ((equal (car p) 1)) :use (s260-binary-pin-is-a-pair
         (:instance s260-observed-command-clock-with-cache (rx (cadr p))) (:instance s260-v2-command-cons-with-cache (rx (cadr p)))
         (:instance s260-reset-establishes-the-command-state-with-cache (rx (cadr p))) (:instance s260-reset-record-at-pair)
         (:instance s260-v2-reset-at-pair (pins rest) (state0 s)) (:instance s260-reset-reference-cycle (rx (cadr p)) (state0 s)))
    :in-theory (union-theories '(s260-ghost-after-command-pin (:e acl2::tp-reset) mv-nth (:e zp) car-cons cdr-cons)
                      (theory 'minimal-theory)))))

(defthmd s260-v2-and-command-state-through-command-prefix
 (implies (and (acl2::tp-pins-p pins) (s260-before-accepted-step-p pins edge rom s) (natp edge) (s260-command-state-with-cache-p prior fixed s g))
   (and (acl2::tp-v2-matches pins (s260-observed-trace pins prior fixed edge ghost) edge rom s)
        (s260-command-state-with-cache-p
         (s260-state-after-pins pins prior fixed) fixed
         (s260-reference-after-pins pins edge rom s)
         (s260-serializer-after-pins pins prior fixed g))))
 :hints (("Goal" :induct (s260-induct-before-step pins prior fixed edge rom s ghost g)
         :in-theory (union-theories '(s260-induct-before-step s260-before-accepted-step-p acl2::tp-pins-p s260-observed-trace
                               s260-state-after-pins s260-reference-after-pins s260-serializer-after-pins endp atom car-cons cdr-cons)
                        (theory 'minimal-theory)))
        ("Subgoal *1/2" :use ((:instance s260-command-at-binary-pin-with-cache (p (car pins)) (rest (cdr pins))
                 (records (s260-observed-trace (cdr pins) (mv-nth 0 (s260-instrumented-rise prior (car pins) fixed)) fixed (1+ (nfix edge))
                                 (mv-nth 1 (s260-observe-source-edge (mv-nth 1 (s260-instrumented-rise prior (car pins) fixed))
                                          (mv-nth 2 (s260-instrumented-rise prior (car pins) fixed)) edge ghost))))))
         :expand ((s260-before-accepted-step-p pins edge rom s) (acl2::tp-pins-p pins) (s260-observed-trace pins prior fixed edge ghost)
                  (s260-state-after-pins pins prior fixed) (s260-reference-after-pins pins edge rom s)
                  (s260-serializer-after-pins pins prior fixed g))
         :in-theory (union-theories '(nfix natp acl2::car-cdr-elim endp atom car-cons cdr-cons) (theory 'minimal-theory)))
        ("Subgoal *1/1" :expand ((acl2::tp-pins-p pins) (:free (rs) (acl2::tp-v2-matches pins rs edge rom s)))
         :in-theory (union-theories '(s260-observed-trace s260-v2-empty s260-state-after-pins s260-reference-after-pins
                               s260-serializer-after-pins endp atom car-cons cdr-cons) (theory 'minimal-theory)))))

; Establish the parked invariant at the real first completion edge.

(defthmd s260-positive-blocks-are-a-proper-list
  (implies (acl2::m5d-positive-blocks plan) (true-listp plan))
  :hints (("Goal" :induct (len plan)
           :in-theory (enable acl2::m5d-positive-blocks true-listp))))

(defthmd s260-an-engine-commit-empties-a-proper-plan
  (b* (((mv next & commit) (acl2::tp-engine rom s)))
    (implies (and (true-listp (acl2::tp-get :plan s)) commit)
             (equal (acl2::tp-get :plan next) nil)))
  :hints (("Goal" :do-not '(preprocess)
           :in-theory (union-theories '(acl2::tp-engine acl2::tp-reply s260-reference-get-after-set
                     true-listp mv-nth (:e zp) (:e equal) (:e binary-+) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-reference-commit-on-a-valid-running-edge-empties-the-plan
  (b* (((mv next & commit) (acl2::tp-cycle (list 1 rx) edge rom s)))
    (implies (and (acl2::m5d-engine-valid rom s) (not (acl2::tp-get :tx s))
                  (not (s260-reference-cancel-p s)) commit)
             (equal (acl2::tp-get :plan next) nil)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-validated-engine-has-a-plan s260-reference-executes-the-engine-on-any-running-noncancel-clock
                 (:instance s260-positive-blocks-are-a-proper-list (plan (acl2::tp-get :plan s)))
                 (:instance s260-an-engine-commit-empties-a-proper-plan (s (s260-receiving-reference s rx))))
           :in-theory (union-theories '(acl2::m5d-engine-valid s260-receiving-keeps-engine-field
                         (:e eq) (:e equal)) (theory 'minimal-theory)))))

(defthmd s260-first-step-origin-length-bounds
  (b* ((rom (s260-trained-tensors))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset))))
    (implies (s260-first-run-origin-p history rx powerup launched running origin)
             (and (natp origin) (<= (len (acl2::tp-get :tape before)) 128))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-launch-context-from-reset (rom (s260-trained-tensors))))
           :in-theory (union-theories '(s260-first-run-origin-p s260-command-invariant
                         natp (:type-prescription len))
                                      (theory 'minimal-theory)))))

(defthmd s260-first-commit-restores-the-command-state-with-a-populated-cache
  (b* ((fixed (s260-source-configuration)) (rom (s260-trained-tensors))
       (p (list 1 finish-rx)) (whole (append segment (list p))) (edge (+ origin (len segment)))
       (before (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       ((mv after & &) (s260-instrumented-rise before p fixed))
       ((mv final & commit) (acl2::tp-cycle p edge rom model))
       (g (s260-compute-ghost-after-pins whole launched fixed origin rom running nil)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp finish-rx) commit
                  (s260-reference-running-input-p whole origin rom running))
             (and (natp origin) (s260-command-state-with-cache-p after fixed final g))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-run-needs-only-reference-running-inputs (pins (append segment (list (list 1 finish-rx)))))
                 s260-the-first-completion-edge-is-reached-with-matched-computation
                 s260-the-first-commit-leaves-the-iterative-engines-idle
                 s260-the-first-commit-marks-exactly-the-input-tape-as-cached
                 s260-first-step-origin-length-bounds
                 (:instance s260-a-reference-commit-on-a-valid-running-edge-empties-the-plan
                   (rx finish-rx) (edge (+ origin (len segment))) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-a-noncancelling-model-commit-starts-a-reply
                   (rx finish-rx) (edge (+ origin (len segment))) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-aligned-engine-has-a-plan
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-the-first-step-counts-match-without-assumed-computation
                   (segment (append segment (list (list 1 finish-rx)))))
                 (:instance s260-uninterrupted-first-step-completion-establishes-the-reply-draining-invariant
                   (segment (append segment (list (list 1 finish-rx)))))
                 (:instance s260-first-step-running-prefix-leaves-the-serial-state-matched
                   (segment (append segment (list (list 1 finish-rx)))))
                 (:instance s260-an-idle-core-and-engines-after-a-clock-establish-parked-keys
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (rx finish-rx) (fixed (s260-source-configuration))))
           :in-theory (union-theories '(s260-command-state-with-cache-p s260-core-matches-running-model
                         s260-physical-counts-match-reference s260-matched-serial-state s260-draining-reply-agrees
                         s260-command-invariant s260-exp-state-after-the-appended-pin s260-exp-reference-after-the-appended-pin
                         nfix natp (:type-prescription len) (:e equal) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory)))))

; State the post-commit theorem on the observed history from reset.

(defthmd s260-first-commit-is-followed-by-the-v2-command-protocol
  (b* ((fixed (s260-source-configuration)) (rom (s260-trained-tensors))
       (p (list 1 finish-rx)) (whole (append segment (list p)))
       (after (s260-state-after-pins whole launched fixed))
       (final (s260-reference-after-pins whole origin rom running))
       (edge (+ origin (len whole)))
       (model (s260-reference-after-pins segment origin rom running))
       ((mv & & commit) (acl2::tp-cycle p (+ origin (len segment)) rom model)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp finish-rx) commit
                  (s260-reference-running-input-p whole origin rom running)
                  (acl2::tp-pins-p suffix) (s260-before-accepted-step-p suffix edge rom final))
             (acl2::tp-v2-matches suffix (s260-observed-trace suffix after fixed edge ghost)
                                  edge rom final)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-commit-restores-the-command-state-with-a-populated-cache
                 (:instance s260-v2-and-command-state-through-command-prefix
                   (pins suffix) (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (edge (+ origin (len (append segment (list (list 1 finish-rx))))))
                   (prior (s260-state-after-pins (append segment (list (list 1 finish-rx)))
                                                launched (s260-source-configuration)))
                   (s (s260-reference-after-pins (append segment (list (list 1 finish-rx)))
                                                origin (s260-trained-tensors) running))
                   (g (s260-compute-ghost-after-pins (append segment (list (list 1 finish-rx)))
                                                      launched (s260-source-configuration)
                                                      origin (s260-trained-tensors) running nil))))
           :in-theory (union-theories '(s260-exp-state-after-the-appended-pin
                         s260-exp-reference-after-the-appended-pin natp (:type-prescription len))
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-the-command-history-after-the-first-commit-satisfies-v2-until-the-next-step
  (b* ((rom (s260-trained-tensors))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (p (list 1 rx)) (owner (1+ (len history))) (origin (1+ owner))
       ((mv running & &) (acl2::tp-cycle p owner rom before))
       (finish (list 1 finish-rx)) (whole (append segment (list finish)))
       (model (s260-reference-after-pins segment origin rom running))
       ((mv & & commit) (acl2::tp-cycle finish (+ origin (len segment)) rom model))
       (final (s260-reference-after-pins whole origin rom running))
       (edge (+ origin (len whole)))
       (prefix (append history (cons p whole)))
       (records (s260-observed-from-reset (append prefix suffix) powerup)))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1) (bitp rx)
                  (true-listp segment) (bitp finish-rx) commit
                  (s260-reference-running-input-p whole origin rom running)
                  (acl2::tp-pins-p suffix) (s260-before-accepted-step-p suffix edge rom final))
             (acl2::tp-v2-matches suffix (nthcdr edge records) edge rom final)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-records-after-any-prefix-of-the-physical-history
                   (prefix (append history (cons (list 1 rx) (append segment (list (list 1 finish-rx)))))))
                 (:instance s260-first-commit-is-followed-by-the-v2-command-protocol
                   (launched (mv-nth 0 (s260-instrumented-rise
                                        (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                                        (list 1 rx) (s260-source-configuration))))
                   (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                                     (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (origin (1+ (1+ (len history))))
                   (ghost (s260-observer-after-pins
                            (append history (cons (list 1 rx) (append segment (list (list 1 finish-rx)))))
                            (s260-post-reset-state powerup) (s260-source-configuration) 1 nil))))
           :expand ((:free (q f seg) (s260-state-after-pins (cons (list 1 rx) seg) q f))
                    (len (cons (list 1 rx) (append segment (list (list 1 finish-rx))))))
           :in-theory (union-theories '(s260-first-run-origin-p s260-exp-state-after-pins-appends
                          acl2::len-of-append associativity-of-+ commutativity-of-+ acl2::commutativity-2-of-+
                          (:e binary-+) endp atom car-cons cdr-cons) (theory 'minimal-theory))))
  :rule-classes nil)
