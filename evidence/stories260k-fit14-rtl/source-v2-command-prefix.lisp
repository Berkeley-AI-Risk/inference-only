(in-package "SV")

(include-book "source-parked-tape" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-parked-packet" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reference-transmitter" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-v2-reset-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(defund s260-nonrunning-view (s) (list (acl2::tp-get :rx s) (acl2::tp-get :partial s)))
(defund s260-nonrunning-inputs (rx s)
  (list 1 rx (if (acl2::tp-get :tx s) 1 0) 0 0 (len (acl2::tp-get :tape s))))
(defund s260-nonrunning-frame (s)
  (b* (((mv frame &) (acl2::tp-packet (and (not (acl2::tp-get :tx s)) (nth 6 (acl2::tp-get :rx s))) (acl2::tp-get :partial s)))) frame))
(defund s260-nonrunning-actions (s)
  (s260-reference-actions (s260-nonrunning-frame s) 0 0 (len (acl2::tp-get :tape s))))
(defund s260-nonrunning-reply (s)
  (s260-reference-reply-kind (s260-nonrunning-frame s) 0 0 (len (acl2::tp-get :tape s))))
(defund s260-nonrunning-effects (edge s)
  (b* ((a (s260-nonrunning-actions s)) (n (len (acl2::tp-get :tape s))) (token (acl2::tp-token (s260-nonrunning-frame s))))
    (append (and (eql (nth 2 a) 1) (list (list :invalidate edge)))
            (and (eql (car a) 1) (list (list :write edge (list :tape n) token))))))
(defund s260-command-next-length (s)
  (b* ((a (s260-nonrunning-actions s)) (n (len (acl2::tp-get :tape s))))
    (cond ((eql (nth 2 a) 1) 0) ((eql (car a) 1) (1+ n)) (t n))))
(defthmd s260-reference-get-after-set
  (equal (acl2::tp-get key (acl2::tp-set field value s)) (if (equal key field) value (acl2::tp-get key s)))
  :hints (("Goal" :in-theory (enable acl2::tp-get acl2::tp-set))))
(defthmd s260-reference-get-after-reply
  (equal (acl2::tp-get key (acl2::tp-reply kind tok s))
         (cond ((equal key :partial) nil) ((equal key :tx) (list (acl2::tp-frame 90 kind tok) 0)) (t (acl2::tp-get key s))))
  :hints (("Goal" :in-theory (enable acl2::tp-reply s260-reference-get-after-set))))
(defthmd s260-command-frame-at-nonrunning-inputs
  (equal (s260-command-frame (s260-nonrunning-view s) (s260-nonrunning-inputs rx s)) (s260-nonrunning-frame s))
  :hints (("Goal" :in-theory (union-theories '(s260-command-frame s260-nonrunning-frame s260-nonrunning-view s260-nonrunning-inputs
                    nth (:e zp) (:e binary-+) (:e eql) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-no-packet-while-already-transmitting
  (implies (acl2::tp-get :tx s) (not (s260-nonrunning-frame s)))
  :hints (("Goal" :in-theory (union-theories '(s260-nonrunning-frame acl2::tp-packet mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-accepted-action-bits
  (let ((a (s260-reference-actions frame 0 0 n)))
    (and (bitp (car a)) (bitp (nth 1 a)) (bitp (nth 2 a)) (bitp (nth 3 a))))
  :hints (("Goal" :in-theory (union-theories '(s260-reference-actions nth (:e bitp) (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-no-actions-without-frame
 (equal (s260-reference-actions nil 0 0 n) '(0 0 0 0))
 :hints (("Goal" :in-theory (enable s260-reference-actions s260-packet-kind-p))))
(defthmd s260-append-length-and-shape
 (and (equal (len (append tape (list tok))) (1+ (len tape))) (equal (consp tape) (< 0 (len tape))))
 :hints (("Goal" :induct (len tape))))
(defthmd s260-bounded-command-next-length
 (implies (<= (len (acl2::tp-get :tape s)) 128)
    (and (natp (s260-command-next-length s)) (<= (s260-command-next-length s) 128)))
 :hints (("Goal" :in-theory (e/d (s260-command-next-length s260-nonrunning-actions s260-reference-actions) (s260-packet-kind-p s260-nonrunning-frame acl2::tp-get acl2::tp-token)))))

(defthmd s260-returned-frame-empties-prefix
  (implies (car (acl2::tp-packet byte partial)) (equal (cadr (acl2::tp-packet byte partial)) nil))
  :hints (("Goal" :in-theory (enable acl2::tp-packet))))
(defthmd s260-packet-has-two-values
  (and (consp (acl2::tp-packet byte partial)) (consp (cdr (acl2::tp-packet byte partial)))
       (equal (mv-nth 1 (acl2::tp-packet byte partial)) (cadr (acl2::tp-packet byte partial))))
  :hints (("Goal" :in-theory (enable acl2::tp-packet))))
(defthmd s260-no-byte-keeps-prefix
 (equal (acl2::tp-packet nil partial) (list nil partial))
 :hints (("Goal" :in-theory (enable acl2::tp-packet))))

(defund s260-legal-frame-kind (f)
  (or (not f) (member-equal (acl2::tp-kind f) '(:malformed 0 1 2))))
(defthmd s260-byte-frame-kind
 (implies (unsigned-byte-p 8 op) (s260-legal-frame-kind (list 165 op lo hi byte)))
 :hints (("Goal" :in-theory (e/d (s260-legal-frame-kind acl2::tp-kind unsigned-byte-p integer-range-p)
                        (acl2::tp-crc acl2::tp-crc-bits)))))
(defthmd s260-decoded-frame-kind
 (implies (s14-frontp s) (s260-legal-frame-kind (s260-command-frame (s14-front-view s) i)))
 :hints (("Goal" :in-theory (union-theories '(s260-command-frame-from-registered-parser s260-parser-completed-frame
                   s260-byte-frame-kind s14-frontp s14-parserp s14-parser-valid (:e s260-legal-frame-kind)) (theory 'minimal-theory)))))
(defthmd s260-command-bits-agree-with-reference-cycle
 (b* (((mv next effects commit) (acl2::tp-cycle (list 1 rx) edge rom s))
      (f (s260-nonrunning-frame s)) (a (s260-nonrunning-actions s))
      (next-front (cadr (s14-ref-clear-step (s260-nonrunning-view s) (s260-nonrunning-inputs rx s))))
      (reply (s260-nonrunning-reply s)) (tx (acl2::tp-get :tx s)))
   (implies (and (not (acl2::tp-get :plan s)) (s260-legal-frame-kind f) (eql (nth 1 a) 0))
     (and (not (acl2::tp-get :plan next)) (not commit) (equal effects (s260-nonrunning-effects edge s))
          (equal (s260-nonrunning-view next) next-front)
          (equal (acl2::tp-get :tx next)
             (cond (tx (acl2::tp-tx-advance tx)) ((eql (nth 3 a) 1) (list (acl2::tp-frame 90 reply 0) 0)) (t nil)))
          (equal (len (acl2::tp-get :tape next)) (s260-command-next-length s)))))
 :hints (("Goal" :cases ((acl2::tp-get :tx s) (car (acl2::tp-packet (nth 6 (acl2::tp-get :rx s)) (acl2::tp-get :partial s))))
     :in-theory (union-theories '(s260-legal-frame-kind s260-nonrunning-view s260-nonrunning-inputs s260-nonrunning-frame
            s260-nonrunning-actions s260-nonrunning-effects s260-nonrunning-reply s260-command-next-length
            s260-reference-actions s260-reference-reply-kind s260-packet-kind-p s14-ref-clear-step
            acl2::tp-cycle acl2::tp-dispatch s260-reference-get-after-reply s260-reference-get-after-set
            s260-no-byte-keeps-prefix s260-packet-has-two-values s260-returned-frame-empties-prefix s260-append-length-and-shape (:e acl2::tp-get) (:e acl2::tp-token) (:e acl2::tp-kind)
            mv-nth nth (:e zp) (:e binary-+) (:e eql) eql (:e equal) (:e len) member-equal
            (:e cdr) (:e car) (:e member-equal) (:e endp) (:e atom) car-cons cdr-cons endp atom binary-append
            (:type-prescription len) len (:e not)) (theory 'minimal-theory))
       :do-not-induct t)))

(defthmd s260-original-groups-in-measured-table
  (implies (s260-projected-paths-known-p paths (cadr (s260-machine)))
    (equal (s260-port-values paths (svex-alist-eval (s260-instrumented-ports) env))
           (s260-port-values paths (svex-alist-eval (cadr (s260-machine)) env))))
  :hints (("Goal" :induct (len paths) :in-theory (union-theories '(len s260-port-values s260-projected-paths-known-p
                   s260-original-port-in-extended-sample endp atom) (theory 'minimal-theory)))))
(defthmd s260-original-groups-on-both-edges
  (implies (s260-projected-paths-known-p paths (cadr (s260-machine)))
    (b* (((mv & pre post) (s260-service-rise prior pins fixed)) ((mv & pre1 post1) (s260-instrumented-rise prior pins fixed)))
      (and (equal (s260-port-values paths pre1) (s260-port-values paths pre))
           (equal (s260-port-values paths post1) (s260-port-values paths post)))))
  :hints (("Goal" :in-theory (union-theories '(s260-instrumented-rise s260-service-rise s260-half-from-driving-env s260-original-groups-in-measured-table
                   mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defund s260-saved-table (prior fixed)
  (s260-register-view '("length" "cached") prior fixed))
(defthmd s260-carry-table
  (b* (((mv next pre post) (s260-instrumented-rise prior pins fixed)))
    (and (equal (s260-saved-table next fixed) (s260-port-values '("length" "cached") post))
         (implies (equal (car pins) 1) (equal (s260-port-values '("length" "cached") pre) (s260-saved-table prior fixed)))))
  :hints (("Goal" :use (stories260k-rtl-internal-probes-extend-both-samples-of-the-same-service-edge
            (:instance stories260k-rtl-clock-carries-serial-and-cursor-registers-into-the-following-sample (group :length))
            (:instance s260-original-groups-on-both-edges (paths '("length" "cached"))))
     :in-theory (union-theories '(s260-saved-table (:e s260-projected-paths-known-p) (:e s260-machine) (:e car) (:e cdr)
            (:e s260-carried-register-paths) (:e member-equal)) (theory 'minimal-theory)))))
(defthmd s260-checked-length-reset
  (and (s260-ports-in-scope-p '("length" "cached") (s260-reset-register-keys))
       (equal (s260-port-values '("length" "cached") (s260-reset-register-snapshot)) '(0 0)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-ports-in-scope-p) (:e s260-reset-register-keys)
                  (:e s260-port-values) (:e s260-reset-register-snapshot)) (theory 'minimal-theory)))))
(defthmd s260-saved-table-after-reset
  (equal (s260-saved-table (mv-nth 0 (s260-instrumented-rise prior (list 0 rx) fixed)) fixed) '(0 0))
  :hints (("Goal" :use (s260-checked-length-reset stories260k-rtl-reset-initializes-service-parser-uarts-and-core-cursor
            (:instance s260-carry-table (pins (list 0 rx)))
            (:instance s260-original-groups-on-both-edges (pins (list 0 rx)) (paths '("length" "cached")))
            (:instance s260-extract-agrees-on-measured-paths (paths '("length" "cached")) (keys (s260-reset-register-keys))
                (env (mv-nth 2 (s260-service-rise prior (list 0 rx) fixed)))))
      :in-theory (union-theories '((:e s260-projected-paths-known-p) (:e s260-machine) (:e car) (:e cdr)) (theory 'minimal-theory)))))
(defthmd s260-byte-parser-fields-as-pins
  (and (equal (nth 2 (cadr (s260-front-sample pre))) (s260-pin "low_byte" pre))
       (equal (nth 3 (cadr (s260-front-sample pre))) (s260-pin "high_byte" pre))
       (equal (s260-parser-tape-word (s260-front-sample pre)) (s260-command-tape-word pre))
       (equal (caar (s260-tx-sample pre)) (s260-pin "sending" pre))
       (equal (s260-front-input pre) (list (s260-pin "rst_n" pre) (s260-pin "uart_rx" pre) (s260-pin "sending" pre)
                       (s260-pin "busy" pre) (s260-pin "done" pre) (s260-pin "length" pre)))
       (equal (s260-port-values '("length" "cached") pre) (list (s260-pin "length" pre) (s260-pin "cached" pre))))
  :hints (("Goal" :in-theory (union-theories '(s260-pin s260-front-sample s260-front-input s260-tx-sample s260-port-values
                 s260-command-tape-word s260-parser-tape-word (:e s260-serial-output-paths) nth (:e car) (:e cdr) (:e consp) (:e endp)
                 (:e zp) (:e binary-+) car-cons cdr-cons endp atom) (theory 'minimal-theory)))))
(defthmd s260-metadata-under-parked-state
  (b* ((s (s260-front-sample pre)) (i (s260-front-input pre)) (frame (s260-command-frame (s14-front-view s) i)))
   (implies (and (s14-frontp s) (s14-control-samplep i) (s260-rx-ports-match pre) (s260-serial-group-holds :response pre post)
                 (eql (nth 0 i) 1) (eql (nth 3 i) 0) (eql (nth 4 i) 0))
      (and (unsigned-byte-p 8 (s260-pin "kind" pre)) (equal (s260-pin "response_token" pre) 0)
          (unsigned-byte-p 8 (s260-pin "low_byte" pre)) (unsigned-byte-p 8 (s260-pin "high_byte" pre))
          (implies (eql (car (s260-reference-actions frame 0 0 (nth 5 i))) 1)
                   (equal (s260-command-tape-word pre) (acl2::tp-token frame))))))
  :hints (("Goal" :use (s260-front-env-matches-pins s260-reply-metadata-env s260-byte-parser-fields-as-pins
         (:instance s260-parked-parser-port-properties (s (s260-front-sample pre)) (i (s260-front-input pre))
            (winner (s260-pin "winner" pre)) (cached (s260-pin "cached" pre)) (addr (s260-core-pin "tape_addr" pre))))
        :in-theory (union-theories '(s260-serial-group-holds s260-table-meta (:e s260-serial-local-names) (:e s260-serial-nextp)
           (:e s260-serial-input-paths) (:e s260-serial-equations) (:e s260-serial-output-paths)
           s260-port-values s260-pin car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp)
           endp atom) (theory 'minimal-theory)))))

(defund s260-original-name-p (path)
 (if (svex-lookup (make-svar :name path) (cadr (s260-machine))) t nil))
(defthmd s260-same-command-contact
 (implies (s260-original-name-p path)
  (b* (((mv & pre post) (s260-service-rise prior pins fixed)) ((mv & p q) (s260-instrumented-rise prior pins fixed)))
    (and (equal (s260-pin path p) (s260-pin path pre)) (equal (s260-pin path q) (s260-pin path post)))))
 :hints (("Goal" :use (s260-pin-in-both-machine-samples) :in-theory (union-theories '(s260-original-name-p) (theory 'minimal-theory)))))
(defthmd s260-same-service-state
 (equal (mv-nth 0 (s260-instrumented-rise prior pins fixed)) (mv-nth 0 (s260-service-rise prior pins fixed)))
 :hints (("Goal" :use (stories260k-rtl-internal-probes-extend-both-samples-of-the-same-service-edge) :in-theory (theory 'minimal-theory))))
(defund s260-command-invariant (prior fixed s g)
  (and (s260-binding-agrees-p (s260-parked-bits) prior)
       (s14-frontp (s260-saved-front prior fixed)) (equal (s14-front-view (s260-saved-front prior fixed)) (s260-nonrunning-view s))
       (s14-ghost-agrees (s260-saved-transmitter prior fixed) g) (equal (s14-ghost-view g) (acl2::tp-get :tx s))
       (equal (s260-saved-table prior fixed) (list (len (acl2::tp-get :tape s)) 0))
       (<= (len (acl2::tp-get :tape s)) 128) (not (acl2::tp-get :plan s))))
(defthmd s260-reset-command-invariant
 (implies (bitp rx)
    (s260-command-invariant (mv-nth 0 (s260-instrumented-rise prior (list 0 rx) fixed)) fixed (acl2::tp-reset) nil))
 :hints (("Goal" :use (s260-parked-after-reset s260-saved-front-after-reset s260-reset-establishes-transmitter s260-saved-table-after-reset
                   (:instance s260-carry-transmitter (pins (list 0 rx))))
      :in-theory (union-theories '(s260-command-invariant s260-nonrunning-view s260-bit-pins-are-four-state s260-same-service-state
                (:e acl2::tp-get) (:e acl2::tp-reset) (:e s14-frontp) (:e s14-front-view) (:e s14-ghost-view) (:e s14-ghost-agrees)
                (:e s260-after-tx-reset) (:e len) (:e <)) (theory 'minimal-theory)))))
(defthmd s260-parked-base-fields
 (let* ((pins (list 1 rx)) (pre (mv-nth 1 (s260-service-rise prior pins fixed))))
  (implies (and (bitp rx) (s260-command-invariant prior fixed s g))
     (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "uart_rx" pre) rx)
          (equal (s260-pin "busy" pre) 0) (equal (s260-pin "done" pre) 0)
          (equal (s260-pin "length" pre) (len (acl2::tp-get :tape s))) (equal (s260-pin "cached" pre) 0)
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
      :in-theory (union-theories '(s260-command-invariant s260-nonrunning-inputs
             s260-same-command-contact (:e s260-original-name-p) (:e s260-parked-work-port-p) (:e bitp) car-cons cdr-cons cons-equal)
               (theory 'minimal-theory)))))

(defthmd s260-nonrunning-inputs-typed
 (implies (and (bitp rx) (<= (len (acl2::tp-get :tape s)) 128))
      (s14-control-samplep (s260-nonrunning-inputs rx s)))
 :hints (("Goal" :in-theory (e/d (s14-control-samplep s260-nonrunning-inputs bitp unsigned-byte-p integer-range-p)
                          (acl2::tp-get)))))
(defthmd s260-nonrunning-input-indices
 (let ((i (s260-nonrunning-inputs rx s)))
  (and (equal (nth 0 i) 1) (equal (nth 1 i) rx) (equal (nth 2 i) (if (acl2::tp-get :tx s) 1 0)) (equal (nth 3 i) 0)
       (equal (nth 4 i) 0) (equal (nth 5 i) (len (acl2::tp-get :tape s)))))
 :hints (("Goal" :in-theory (union-theories '(s260-nonrunning-inputs nth (:e zp) (:e binary-+) car-cons cdr-cons)
                                  (theory 'minimal-theory)))))
(defthmd s260-nonrunning-sample-is-permitted
 (implies (and (bitp rx) (<= (len (acl2::tp-get :tape s)) 128))
          (s260-command-sample-p (s260-nonrunning-inputs rx s) winner))
 :hints (("Goal" :use (s260-nonrunning-inputs-typed s260-nonrunning-input-indices)
     :in-theory (union-theories '(s260-command-sample-p (:e eql)) (theory 'minimal-theory)))))
(defthmd s260-measured-command-fields
 (and (equal (s260-port-values (s260-serial-output-paths :dispatch) pre)
             (list (s260-pin "append_ok" pre) (s260-pin "start" pre) (s260-pin "clear" pre) (s260-pin "respond" pre)))
      (equal (s260-port-values (s260-serial-output-paths :response) pre)
             (list (s260-pin "kind" pre) (s260-pin "response_token" pre)))
      (equal (s260-measured-response pre)
             (list (s260-pin "rst_n" pre) (s260-pin "respond" pre) (s260-pin "kind" pre) (s260-pin "response_token" pre))))
 :hints (("Goal" :in-theory (enable s260-pin s260-port-values s260-measured-response s260-reply-pins))))
(defthmd s260-sampled-command-from-invariant
 (b* ((pins (list 1 rx)) ((mv next pre &) (s260-service-rise prior pins fixed)) (a (s260-nonrunning-actions s))
     (frame (s260-nonrunning-frame s)))
   (implies (and (bitp rx) (s260-command-invariant prior fixed s g))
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
     :use (s260-parked-base-fields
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
     :in-theory (union-theories '(s260-command-invariant s260-nonrunning-actions s260-nonrunning-reply s260-nonrunning-inputs-typed
            s260-nonrunning-sample-is-permitted s260-nonrunning-input-indices s260-bit-pins-are-four-state (:e bitp) (:e 4vec-p)
            (:e member-equal) (:e eql) car-cons cdr-cons cons-equal) (theory 'minimal-theory)))))

(defthmd s260-command-strobes-by-position
 (implies (equal (s260-port-values (s260-serial-output-paths :dispatch) pre) a)
    (and (equal (s260-pin "append_ok" pre) (car a)) (equal (s260-pin "start" pre) (nth 1 a))
         (equal (s260-pin "clear" pre) (nth 2 a)) (equal (s260-pin "respond" pre) (nth 3 a))))
 :hints (("Goal" :use (s260-measured-command-fields)
     :in-theory (union-theories '(nth (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-reached-length-is-eight-bits
 (implies (<= (len tape) 128) (and (unsigned-byte-p 8 (len tape)) (equal (loghead 8 (1+ (len tape))) (1+ (len tape)))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p))))
(defthmd s260-command-bounds-and-enables
 (let ((a (s260-nonrunning-actions s)))
  (and (bitp (car a)) (bitp (nth 1 a)) (bitp (nth 2 a)) (bitp (nth 3 a))
       (implies (acl2::tp-get :tx s) (equal (nth 3 a) 0))))
 :hints (("Goal" :use ((:instance s260-accepted-action-bits (frame (s260-nonrunning-frame s)) (n (len (acl2::tp-get :tape s)))))
        :in-theory (union-theories '(s260-nonrunning-actions s260-no-packet-while-already-transmitting
             s260-no-actions-without-frame (:e nth)) (theory 'minimal-theory)))))
(defthmd s260-tape-record-after-append
 (equal (s260-effect-rows :write edge (if app (list (list :tape (list :tape n) token)) nil))
        (if app (list (list :write edge (list :tape n) token)) nil))
 :hints (("Goal" :in-theory (enable s260-effect-rows))))

(defthmd s260-parked-physical-command
 (b* ((pins (list 1 rx)) ((mv & pre &) (s260-instrumented-rise prior pins fixed)) (a (s260-nonrunning-actions s)))
    (implies (and (bitp rx) (s260-command-invariant prior fixed s g))
      (and (s260-parked-table-inputs-p pre)
          (equal (s260-pin "append_ok" pre) (car a)) (equal (s260-pin "start" pre) (nth 1 a))
          (equal (s260-pin "clear" pre) (nth 2 a)) (equal (s260-pin "respond" pre) (nth 3 a))
          (equal (s260-pin "length" pre) (len (acl2::tp-get :tape s))) (equal (s260-pin "cached" pre) 0)
          (implies (eql (car a) 1) (equal (s260-command-tape-word pre) (acl2::tp-token (s260-nonrunning-frame s)))))))
 :hints (("Goal" :do-not '(preprocess) :do-not-induct t
      :use (s260-parked-base-fields s260-sampled-command-from-invariant s260-command-bounds-and-enables
                 (:instance s260-reached-length-is-eight-bits (tape (acl2::tp-get :tape s)))
                 (:instance s260-command-strobes-by-position (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (a (s260-nonrunning-actions s))))
      :in-theory (union-theories '(s260-command-invariant s260-parked-table-inputs-p s260-command-tape-word s260-same-command-contact
                 (:e s260-original-name-p) (:e unsigned-byte-p)) (theory 'minimal-theory)))))
(defthmd s260-command-effects-and-length-on-source
 (b* (((mv next pre post) (s260-instrumented-rise prior (list 1 rx) fixed)) (a (s260-nonrunning-actions s)))
    (implies (and (bitp rx) (s260-command-invariant prior fixed s g))
       (and (equal (s260-saved-table next fixed) (list (s260-command-next-length s) 0))
            (equal (cadr (mv-nth 0 (s260-observe-source-edge pre post edge ghost))) (s260-nonrunning-effects edge s))
            (implies (eql (nth 1 a) 0) (s260-binding-agrees-p (s260-parked-bits) next)))))
 :hints (("Goal" :do-not '(preprocess) :do-not-induct t
       :cases ((equal (car (s260-nonrunning-actions s)) 1) (equal (nth 2 (s260-nonrunning-actions s)) 1))
       :use (s260-parked-physical-command s260-command-bounds-and-enables s260-parked-table-result
             (:instance s260-carry-table (pins (list 1 rx))) (:instance s260-reached-length-is-eight-bits (tape (acl2::tp-get :tape s)))
             stories260k-rtl-before-start-only-clear-and-tape-write-can-produce-effects)
       :in-theory (union-theories '(s260-command-invariant s260-nonrunning-effects s260-command-next-length
            s260-effect-rows binary-append (:e eql) (:e equal) (:e endp) endp atom (:e car) (:e cdr)
            (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defund s260-reply-after-command (s)
  (let ((tx (acl2::tp-get :tx s)) (a (s260-nonrunning-actions s)))
    (cond (tx (acl2::tp-tx-advance tx)) ((eql (nth 3 a) 1) (list (acl2::tp-frame 90 (s260-nonrunning-reply s) 0) 0)) (t nil))))
(defthmd s260-measured-prefix-response
 (b* ((pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (row (s260-measured-response pre)) (tx (acl2::tp-get :tx s)))
   (implies (and (bitp rx) (s260-command-invariant prior fixed s g))
        (and (s260-admissible-response-p row tx) (equal (s260-reference-response tx row) (s260-reply-after-command s)))))
 :hints (("Goal" :do-not '(preprocess) :do-not-induct t
       :use (s260-parked-base-fields s260-sampled-command-from-invariant s260-command-bounds-and-enables
                  (:instance s260-command-strobes-by-position (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (a (s260-nonrunning-actions s)))
                  (:instance s260-measured-command-fields (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
       :in-theory (union-theories '(s260-measured-command-fields s260-admissible-response-p s260-reference-response s260-reply-after-command
               (:e unsigned-byte-p) (:e eql) car-cons cdr-cons) (theory 'minimal-theory)))))
(defund s260-next-command-ghost (prior rx fixed g)
  (b* (((mv & pre &) (s260-service-rise prior (list 1 rx) fixed)))
    (s260-next-reply-ghost (s260-saved-transmitter prior fixed) g (s260-measured-response pre))))
(defthmd s260-tx-after-command
 (b* (((mv next & post) (s260-instrumented-rise prior (list 1 rx) fixed)) (gn (s260-next-command-ghost prior rx fixed g)))
    (implies (and (bitp rx) (s260-command-invariant prior fixed s g))
       (and (s14-ghost-agrees (s260-saved-transmitter next fixed) gn) (equal (s14-ghost-view gn) (s260-reply-after-command s))
            (equal (s260-pin "uart_tx" post) (acl2::tp-tx-pin (s260-reply-after-command s))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-measured-prefix-response
            (:instance s260-response-step-on-source (pins (list 1 rx)))
            (:instance s260-v2-response-advance (s (s260-saved-transmitter prior fixed))
                 (row (s260-measured-response (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))))
          :in-theory (union-theories '(s260-command-invariant s260-next-command-ghost s260-same-service-state s260-same-command-contact
                (:e s260-original-name-p) (:e bitp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-v2-pin-is-binary
 (bitp (acl2::tp-tx-pin tx))
 :hints (("Goal" :in-theory (union-theories '(acl2::tp-tx-pin (:e bitp)) (theory 'minimal-theory)))))
(defthmd s260-binary-pin-word-is-itself
 (implies (bitp pin) (equal (s260-pin-word pin 1 nil) pin))
 :hints (("Goal" :in-theory (union-theories '(bitp (:e s260-pin-word)) (theory 'minimal-theory)))))
(defthmd s260-equal-read-batches-match
 (implies (true-listp effects) (acl2::tp-v2-match-reads effects effects seen))
 :hints (("Goal" :induct (acl2::tp-v2-match-reads effects effects seen)
         :in-theory (enable acl2::tp-v2-match-reads))))
(defthmd s260-records-match-their-own-effects
 (implies (true-listp effects) (acl2::tp-v2-effects-okp effects effects))
 :hints (("Goal" :in-theory (enable s260-equal-read-batches-match acl2::tp-v2-effects-okp))))
(defthmd s260-parked-effect-shape
 (true-listp (s260-nonrunning-effects edge s))
 :hints (("Goal" :in-theory (enable s260-nonrunning-effects))))
(defthmd s260-observed-command-clock
 (b* ((pins (list 1 rx)) ((mv next pre post) (s260-instrumented-rise prior pins fixed))
      ((mv ref effects commit) (acl2::tp-cycle pins edge rom s))
      (record (mv-nth 0 (s260-observe-source-edge pre post edge ghost))))
   (implies (and (bitp rx) (s260-command-invariant prior fixed s g) (eql (nth 1 (s260-nonrunning-actions s)) 0))
     (and (s260-command-invariant next fixed ref (s260-next-command-ghost prior rx fixed g)) (not commit)
          (true-listp record) (equal (len record) 2)
          (equal (car record) (list (cons :uart-tx (acl2::tp-tx-pin (acl2::tp-get :tx ref)))))
          (acl2::tp-v2-effects-okp effects (cadr record)))))
 :hints (("Goal" :do-not '(preprocess) :do-not-induct t
    :use (s260-command-bits-agree-with-reference-cycle s260-sampled-command-from-invariant
          s260-command-effects-and-length-on-source s260-tx-after-command s260-bounded-command-next-length
          s260-parked-effect-shape
          (:instance s260-observed-record-reports-physical-tx (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
                     (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))))
    :in-theory (union-theories '(s260-command-invariant s260-reply-after-command s260-same-service-state
            s260-binary-pin-word-is-itself s260-v2-pin-is-binary s260-records-match-their-own-effects) (theory 'minimal-theory)))))

; This predicate depends only on the reference state and the external inputs.
; Each clock through which no STEP has been accepted belongs to the prefix.
(defun s260-before-accepted-step-p (pins edge rom s)
  (if (endp pins) t
    (b* ((p (car pins)) ((mv next & &) (acl2::tp-cycle p edge rom s)))
      (and (or (not (eql (car p) 1)) (eql (nth 1 (s260-nonrunning-actions s)) 0))
           (s260-before-accepted-step-p (cdr pins) (1+ (nfix edge)) rom next)))))
(defund s260-ghost-after-command-pin (p prior fixed g)
  (if (equal (car p) 1) (s260-next-command-ghost prior (cadr p) fixed g) nil))
(defthmd s260-v2-command-cons
 (b* ((p (list 1 rx)) ((mv & pre post) (s260-instrumented-rise prior p fixed))
      ((mv record &) (s260-observe-source-edge pre post edge ghost)) ((mv ref & &) (acl2::tp-cycle p edge rom s)))
   (implies (and (bitp rx) (s260-command-invariant prior fixed s g) (eql (nth 1 (s260-nonrunning-actions s)) 0))
     (equal (acl2::tp-v2-matches (cons p rest) (cons record records) edge rom s)
            (acl2::tp-v2-matches rest records (1+ edge) rom ref))))
 :hints (("Goal" :use (s260-observed-command-clock)
     :expand ((:free (r rs) (acl2::tp-v2-matches (cons (list 1 rx) rest) (cons r rs) edge rom s)))
     :in-theory (union-theories '(car-cons cdr-cons endp atom (:e consp)) (theory 'minimal-theory)))))
(defthmd s260-binary-pin-is-a-pair
 (implies (and (true-listp p) (equal (len p) 2) (bitp (car p)))
     (and (implies (equal (car p) 1) (equal p (list 1 (cadr p))))
          (implies (not (equal (car p) 1)) (equal p (list 0 (cadr p))))))
 :hints (("Goal" :expand ((len p) (len (cdr p)) (true-listp p) (true-listp (cdr p)))
     :in-theory (enable bitp))) :rule-classes ((:forward-chaining :trigger-terms ((len p)))))
(defthmd s260-command-at-binary-pin
 (b* (((mv next pre post) (s260-instrumented-rise prior p fixed)) ((mv record &) (s260-observe-source-edge pre post edge ghost))
      ((mv ref & &) (acl2::tp-cycle p edge rom s)))
   (implies (and (true-listp p) (equal (len p) 2) (bitp (car p)) (bitp (cadr p)) (s260-command-invariant prior fixed s g)
                (or (not (eql (car p) 1)) (eql (nth 1 (s260-nonrunning-actions s)) 0)))
      (and (s260-command-invariant next fixed ref (s260-ghost-after-command-pin p prior fixed g))
           (equal (acl2::tp-v2-matches (cons p rest) (cons record records) edge rom s)
                  (acl2::tp-v2-matches rest records (1+ edge) rom ref)))))
 :hints (("Goal" :cases ((equal (car p) 1)) :use (s260-binary-pin-is-a-pair
         (:instance s260-observed-command-clock (rx (cadr p))) (:instance s260-v2-command-cons (rx (cadr p)))
         (:instance s260-reset-command-invariant (rx (cadr p))) (:instance s260-reset-record-at-pair)
         (:instance s260-v2-reset-at-pair (pins rest) (state0 s)) (:instance s260-reset-reference-cycle (rx (cadr p)) (state0 s)))
    :in-theory (union-theories '(s260-ghost-after-command-pin (:e acl2::tp-reset) mv-nth (:e zp) car-cons cdr-cons)
                      (theory 'minimal-theory)))))
(defun s260-induct-before-step (pins prior fixed edge rom s ghost g)
  (if (endp pins) (list prior fixed edge rom s ghost g)
    (b* ((p (car pins)) ((mv next pre post) (s260-instrumented-rise prior p fixed)) ((mv & owner) (s260-observe-source-edge pre post edge ghost))
         ((mv ref & &) (acl2::tp-cycle p edge rom s)))
      (s260-induct-before-step (cdr pins) next fixed (1+ (nfix edge)) rom ref owner (s260-ghost-after-command-pin p prior fixed g)))))
(defthmd s260-v2-before-step-from-invariant
 (implies (and (acl2::tp-pins-p pins) (s260-before-accepted-step-p pins edge rom s) (natp edge) (s260-command-invariant prior fixed s g))
   (acl2::tp-v2-matches pins (s260-observed-trace pins prior fixed edge ghost) edge rom s))
 :hints (("Goal" :induct (s260-induct-before-step pins prior fixed edge rom s ghost g)
         :in-theory (union-theories '(s260-induct-before-step s260-before-accepted-step-p acl2::tp-pins-p s260-observed-trace endp atom car-cons cdr-cons)
                        (theory 'minimal-theory)))
        ("Subgoal *1/2" :use ((:instance s260-command-at-binary-pin (p (car pins)) (rest (cdr pins))
                 (records (s260-observed-trace (cdr pins) (mv-nth 0 (s260-instrumented-rise prior (car pins) fixed)) fixed (1+ (nfix edge))
                                 (mv-nth 1 (s260-observe-source-edge (mv-nth 1 (s260-instrumented-rise prior (car pins) fixed))
                                          (mv-nth 2 (s260-instrumented-rise prior (car pins) fixed)) edge ghost))))))
         :expand ((s260-before-accepted-step-p pins edge rom s) (acl2::tp-pins-p pins) (s260-observed-trace pins prior fixed edge ghost))
         :in-theory (union-theories '(nfix natp acl2::car-cdr-elim endp atom car-cons cdr-cons) (theory 'minimal-theory)))
        ("Subgoal *1/1" :expand ((acl2::tp-pins-p pins) (:free (rs) (acl2::tp-v2-matches pins rs edge rom s)))
         :in-theory (union-theories '(s260-observed-trace s260-v2-empty endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm stories260k-rtl-every-command-history-before-an-accepted-step-satisfies-v2
 (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)))
   (let ((records (s260-observed-from-reset history powerup)))
     (and (equal (car records) '(((:uart-tx . 1)) ((:reset))))
          (acl2::tp-v2-matches history (cdr records) 1 rom (acl2::tp-reset)))))
 :hints (("Goal" :use (stories260k-rtl-first-record-from-the-configured-source-is-the-compulsory-v2-reset
        (:instance s260-reset-command-invariant (rx 1) (fixed (s260-source-configuration))
                   (prior (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup)))
        (:instance s260-v2-before-step-from-invariant (pins history) (edge 1) (s (acl2::tp-reset)) (g nil) (ghost nil)
              (fixed (s260-source-configuration)) (prior (mv-nth 0 (s260-instrumented-rise
                         (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup) '(0 1) (s260-source-configuration)))))
        (:instance stories260k-rtl-every-reset-edge-produces-exactly-the-v2-reset-record-and-clears-the-owner
                   (rx 1) (edge 0) (ghost nil) (fixed (s260-source-configuration)) (prior (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup))))
        :expand ((:free (prior fixed) (s260-observed-trace (cons '(0 1) history) prior fixed 0 nil)))
        :in-theory (union-theories '(s260-observed-from-reset (:e bitp) mv-nth (:e zp) car-cons cdr-cons endp atom (:e consp) (:e natp) (:e nfix) (:e binary-+))
                    (theory 'minimal-theory))))
 :rule-classes nil)
