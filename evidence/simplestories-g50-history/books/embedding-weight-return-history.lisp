(in-package "SV")

(include-book "embedding-weight-word-transaction" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-beat-delivery" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-command-transaction" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))

(defund fq468-weight-witness-field (key witness)
  (cdr (assoc-eq key witness)))

(defund fq468-weight-bank-service-window (bank dispatch-clocks stalls before-return tail-clocks post-clocks
                                              admission allocation envs outs image)
  (case bank
    (0 (fq468-owned-weight-service-window-0 dispatch-clocks stalls before-return tail-clocks post-clocks
                                           admission allocation envs outs image))
    (1 (fq468-owned-weight-service-window-1 dispatch-clocks stalls before-return tail-clocks post-clocks
                                           admission allocation envs outs image))
    (2 (fq468-owned-weight-service-window-2 dispatch-clocks stalls before-return tail-clocks post-clocks
                                           admission allocation envs outs image))
    (3 (fq468-owned-weight-service-window-3 dispatch-clocks stalls before-return tail-clocks post-clocks
                                           admission allocation envs outs image))
    (otherwise nil)))

(defund fq468-weight-bank-read-and-reply-window (bank dispatch-clocks stalls before-return tail-clocks post-clocks
                                                admission allocation envs outs image)
  (case bank
    (0 (fq468-weight-bank-read-and-reply-window-0 dispatch-clocks stalls before-return tail-clocks post-clocks
                                                admission allocation envs outs image))
    (1 (fq468-weight-bank-read-and-reply-window-1 dispatch-clocks stalls before-return tail-clocks post-clocks
                                                admission allocation envs outs image))
    (2 (fq468-weight-bank-read-and-reply-window-2 dispatch-clocks stalls before-return tail-clocks post-clocks
                                                admission allocation envs outs image))
    (3 (fq468-weight-bank-read-and-reply-window-3 dispatch-clocks stalls before-return tail-clocks post-clocks
                                                admission allocation envs outs image))
    (otherwise nil)))

(defthm fq468-auth-queue-windows-complete-the-weight-bank-service-window
  (let ((dispatch (fq468-after-clocks dispatch-clocks (+ 2 admission))))
    (implies (and (fq468-weight-bank-read-and-reply-window bank dispatch-clocks stalls before-return tail-clocks post-clocks
                                                        admission allocation envs outs image)
                  (fq468-auth-admission-to-dispatch-window dispatch-clocks admission envs outs)
                  (fq468-auth-dispatch-to-response-head-window stalls dispatch envs outs))
             (fq468-weight-bank-service-window bank dispatch-clocks stalls before-return tail-clocks post-clocks
                                              admission allocation envs outs image)))
  :hints (("Goal"
           :in-theory (e/d (fq468-weight-bank-read-and-reply-window fq468-weight-bank-service-window
                            fq468-owned-weight-service-window-0 fq468-owned-weight-service-window-1
                            fq468-owned-weight-service-window-2 fq468-owned-weight-service-window-3)
                           (fq468-after-clocks fq468-auth-admission-to-dispatch-window fq468-auth-dispatch-to-response-head-window))
           :do-not-induct t))
  :rule-classes nil)

; The receipt describes clocks on this execution. Its data come from the
; tracked physical transaction, and its issue rank must match the return rank.
(defund fq468-weight-return-witness-p (witness base rank accept envs outs image)
  (let* ((request (fq468-weight-witness-field :request witness))
         (request-clocks (fq468-weight-witness-field :request-clocks witness))
         (dispatch-clocks (fq468-weight-witness-field :dispatch-clocks witness))
         (owner-clocks (fq468-weight-witness-field :owner-clocks witness))
         (fifo-clocks (fq468-weight-witness-field :fifo-clocks witness))
         (stalls (fq468-weight-witness-field :stalls witness))
         (allocation (fq468-weight-witness-field :allocation witness))
         (before-return (fq468-weight-witness-field :before-return witness))
         (tail-clocks (fq468-weight-witness-field :tail-clocks witness))
         (post-clocks (fq468-weight-witness-field :post-clocks witness))
         (admission (fq468-after-clocks request-clocks (+ 2 request)))
         (dispatch (fq468-after-clocks dispatch-clocks (+ 2 admission)))
         (retire (fq468-after-clocks owner-clocks (+ 2 admission)))
         (bank (loghead 2 (logtail 7 (+ base rank)))))
    (and (equal (fq468-weight-accounting-pin 'issued-seen request outs) rank)
         (fq468-weight-accounting-state base request outs)
         (fq468-weight-accounting-clock request envs outs)
         (equal (fq468-weight-accounting-pin 'issue-seen request outs) 1)
         (fq468-weight-shell-transaction request-clocks owner-clocks fifo-clocks request envs outs)
         (fq468-weight-bank-service-window bank dispatch-clocks stalls before-return tail-clocks post-clocks
                                           admission allocation envs outs image)
         (equal (fq468-after-clocks stalls (+ 2 dispatch)) retire)
         (fq468-clock (fq468-auth-service-edge-fsm-constraints) retire envs outs)
         (equal (fq468-after-clocks fifo-clocks (+ 2 retire)) accept))))

(defmacro fq468-prove-weight-witness-bank (bank)
  (let* ((suffix (str::natstr bank))
         (source (intern-in-package-of-symbol
                   (concatenate 'string "FQ468-G50-TRACKED-GROUP-REQUEST-SUPPLIES-ITS-AUTHENTICATED-ADAPTER-WORD-" suffix)
                   'fq468))
         (result (intern-in-package-of-symbol
                   (concatenate 'string "FQ468-WEIGHT-WITNESS-PROVIDES-ITS-IMAGE-WORD-" suffix)
                   'fq468)))
    `(local (defthm ,result
       (let* ((outs (fq468-outputs envs initst))
              (address (+ base rank)))
         (implies (and (fq468-weight-return-witness-p witness base rank accept envs outs image)
                       (equal (loghead 2 (logtail 7 address)) ,bank))
                  (and (fq468-width-input-transfer-p accept outs)
                       (equal (fq468-weight-accounting-pin 'receive-seen accept outs) 1)
                       (unsigned-byte-p 256 (nth address image))
                       (equal (fq468-width-pin 'word-seen accept outs) (nth address image)))))
       :hints (("Goal"
                :use ((:instance ,source
                        (k (fq468-weight-witness-field :request witness))
                        (request-clocks (fq468-weight-witness-field :request-clocks witness))
                        (dispatch-clocks (fq468-weight-witness-field :dispatch-clocks witness))
                        (owner-clocks (fq468-weight-witness-field :owner-clocks witness))
                        (fifo-clocks (fq468-weight-witness-field :fifo-clocks witness))
                        (stalls (fq468-weight-witness-field :stalls witness))
                        (allocation (fq468-weight-witness-field :allocation witness))
                        (before-return (fq468-weight-witness-field :before-return witness))
                        (tail-clocks (fq468-weight-witness-field :tail-clocks witness))
                        (post-clocks (fq468-weight-witness-field :post-clocks witness))))
                :in-theory (e/d (fq468-weight-return-witness-p fq468-weight-bank-service-window)
                                (fq468-outputs fq468-weight-witness-field fq468-weight-accounting-pin
                                 fq468-after-clocks fq468-clock fq468-width-input-transfer-p fq468-width-pin fq468-weight-shell-transaction
                                 fq468-weight-accounting-state fq468-weight-accounting-clock
                                 nth loghead logtail unsigned-byte-p))
                :do-not-induct t))
       :rule-classes nil))))

(fq468-prove-weight-witness-bank 0)
(fq468-prove-weight-witness-bank 1)
(fq468-prove-weight-witness-bank 2)
(fq468-prove-weight-witness-bank 3)

(defthm fq468-g50-weight-return-witness-provides-the-image-word
  (let* ((outs (fq468-outputs envs initst))
         (address (+ base rank)))
    (implies (fq468-weight-return-witness-p witness base rank accept envs outs image)
             (and (fq468-width-input-transfer-p accept outs)
                  (equal (fq468-weight-accounting-pin 'receive-seen accept outs) 1)
                  (unsigned-byte-p 256 (nth address image))
                  (equal (fq468-width-pin 'word-seen accept outs) (nth address image)))))
  :hints (("Goal"
           :use ((:instance fq468-weight-witness-provides-its-image-word-0)
                 (:instance fq468-weight-witness-provides-its-image-word-1)
                 (:instance fq468-weight-witness-provides-its-image-word-2)
                 (:instance fq468-weight-witness-provides-its-image-word-3)
                 (:instance bitops::unsigned-byte-p-of-loghead
                   (acl2::size 2) (acl2::size1 2) (acl2::i (logtail 7 (+ base rank)))))
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (fq468-outputs fq468-weight-return-witness-p fq468-width-input-transfer-p fq468-width-pin
                            fq468-weight-accounting-pin
                            nth loghead logtail bitops::unsigned-byte-p-of-loghead))
           :do-not-induct t))
  :rule-classes nil)

; Keep START fixed so a receipt cannot name a request from an older group.
(defun fq468-weight-return-witnesses-match (n k start base rank witnesses envs outs image)
  (if (zp n)
      (equal witnesses nil)
    (if (fq468-width-input-transfer-p k outs)
        (and (consp witnesses)
             (let ((request (fq468-weight-witness-field :request (car witnesses))))
               (and (natp start) (natp request)
                    (<= start request) (< request k)
                    (evenp (- request start))))
             (fq468-weight-return-witness-p (car witnesses) base rank k envs outs image)
             (fq468-weight-return-witnesses-match (1- n) (+ 2 k) start base (+ 1 rank)
                                                  (cdr witnesses) envs outs image))
      (fq468-weight-return-witnesses-match (1- n) (+ 2 k) start base rank witnesses envs outs image))))

(local (defthm fq468-next-weight-word-advances-the-image-list
  (implies (and (natp address) (natp count))
           (equal (take (+ 1 count) (nthcdr address image))
                  (cons (nth address image) (take count (nthcdr (+ 1 address) image)))))
  :hints (("Goal" :use ((:instance acl2::nthcdr-of-nthcdr (acl2::a 1) (acl2::b address) (acl2::x image)))
           :expand ((take (+ 1 count) (nthcdr address image)))
           :in-theory (enable acl2::car-of-nthcdr nthcdr)))
  :rule-classes nil))

(defthm fq468-g50-weight-return-witnesses-determine-the-accepted-image-region
  (let* ((outs (fq468-outputs envs initst))
         (accepted (fq468-width-board-input-words n k outs)))
    (implies (and (natp base) (natp rank)
                  (fq468-weight-return-witnesses-match n k start base rank witnesses envs outs image))
             (and (equal (len accepted) (len witnesses))
                  (qpw-wordsp accepted)
                  (equal accepted (take (len witnesses) (nthcdr (+ base rank) image))))))
  :hints (("Goal"
           :induct (fq468-weight-return-witnesses-match n k start base rank witnesses envs (fq468-outputs envs initst) image)
           :in-theory (e/d (fq468-weight-return-witnesses-match fq468-width-board-input-words qpw-wordsp)
                           (fq468-weight-return-witness-p fq468-width-input-transfer-p fq468-width-pin
                            fq468-outputs nth nthcdr take unsigned-byte-p))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-g50-weight-return-witness-provides-the-image-word
                   (witness (car witnesses)) (accept k))
                 (:instance fq468-next-weight-word-advances-the-image-list
                   (address (+ base rank)) (count (len (cdr witnesses)))))))
  :rule-classes nil)

(defthm fq468-g50-qualified-authenticated-group-supplies-all-reference-stripes
  (let* ((outs (fq468-outputs envs initst))
         (base (+ 171480 (* 640 group)))
         (end (fq468-after-clocks n k))
         (beats (fq468-embedding-accepted-beats (+ 1 n) k outs))
         (packed (acl2::ssv-region image base 640)))
    (implies (and (natp n) (natp group) (< group 63) (natp pair) (< pair 128)
                  (fq468-weight-return-witnesses-match n k k base 0 witnesses envs outs image)
                  (equal (len witnesses) 640)
                  (fq468-width-board-window n k envs outs)
                  (fq468-beat-delivery-window n k envs outs)
                  (equal (car (fq468-width-snapshot k outs)) 0)
                  (equal (fq468-beat-pending k outs) nil)
                  (fq468-beat-retirement-sample end envs outs))
             (and (equal (len beats) 256)
                  (equal (nth (* 2 pair) beats) (acl2::ssv-stripe packed (* 2 pair)))
                  (equal (nth (+ 1 (* 2 pair)) beats) (acl2::ssv-stripe packed (+ 1 (* 2 pair)))))))
  :hints (("Goal"
           :use ((:instance fq468-g50-weight-return-witnesses-determine-the-accepted-image-region
                   (start k) (base (+ 171480 (* 640 group))) (rank 0))
                 fq468-g50-embedding-consumes-the-reference-stripes-of-the-completed-group)
           :in-theory (e/d (acl2::ssv-region)
                           (fq468-outputs fq468-after-clocks fq468-beat-retirement-sample fq468-embedding-accepted-beats
                            fq468-width-board-window fq468-beat-delivery-window fq468-width-board-input-words
                            fq468-weight-return-witnesses-match qpw-wordsp nth nthcdr take
                            acl2::ssv-stripe acl2::ssv-pack-words))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-accepted-weight-word-selects-the-retirement-that-supplied-it
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 k))
         (accept (fq468-after-clocks n start))
         (rank (len (fq468-q2-accepted :response t n start outs)))
         (retire (fq468-after-clocks a start)))
    (implies (and (natp n)
                  (equal a (fq468-q2-admission-offset :response n start rank outs))
                  (fq468-q2-reset-release-clock :response k envs outs)
                  (fq468-q2-window :response n start envs outs)
                  (fq468-q2-live-clock :response accept envs outs)
                  (fq468-embedding-reader-reply-clock accept envs outs)
                  (fq468-shell-response-origin-clock retire envs outs)
                  (fq468-weight-word-input-clock accept envs outs)
                  (equal (fq468-model-service-pin 'response-fault retire outs) 0))
             (and (natp a) (< a n)
                  (equal (fq468-auth-queue-control-pin 'retire-seen retire outs) 1)
                  (fq468-shell-service-response-clock retire envs outs)
                  (fq468-shell-counted-retirement-window :response (- (- n a) 1) retire envs outs)
                  (fq468-width-input-transfer-p accept outs)
                  (equal (fq468-weight-accounting-pin 'receive-seen accept outs) 1)
                  (equal (fq468-width-pin 'word-seen accept outs)
                         (fq468-model-service-pin 'response-data retire outs)))))
  :hints (("Goal"
           :use (fq468-g50-embedding-response-selects-its-authenticated-retirement-from-reset-release
                 (:instance fq468-g50-error-free-owned-weight-reply-enters-the-width-adapter
                   (k (fq468-after-clocks n (+ 2 k)))))
           :in-theory (disable fq468-q2-reset-release-clock fq468-q2-window fq468-q2-live-clock
                               fq468-q2-accepted fq468-q2-admission-offset fq468-after-clocks fq468-outputs
                               fq468-embedding-reader-reply-clock fq468-shell-response-origin-clock
                               fq468-weight-word-input-clock fq468-model-service-pin fq468-auth-queue-control-pin
                               fq468-shell-service-response-clock fq468-shell-counted-retirement-window
                               fq468-width-input-transfer-p fq468-weight-accounting-pin fq468-width-pin
                               fq468-embedding-memory-pin)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-weight-reply-derives-its-shell-transaction-on-the-common-epoch
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 k))
         (accept (fq468-after-clocks n start))
         (admit (fq468-after-clocks b start))
         (request (fq468-after-clocks r start))
         (rank (fq468-auth-transfer-count 'retire-seen a start outs)))
    (implies (and (fq468-embedding-reply-epoch n a k envs outs)
                  (equal b (fq468-auth-transfer-offset 'admit-seen a start rank outs))
                  (equal r (fq468-q2-admission-offset :request b start (len (fq468-q2-accepted :request t b start outs)) outs))
                  (fq468-shell-request-origin-clock admit envs outs)
                  (fq468-q2-reset-release-clock :request k envs outs)
                  (fq468-q2-window :request b start envs outs)
                  (fq468-embedding-reader-request-clock request envs outs)
                  (fq468-weight-word-input-clock accept envs outs))
             (fq468-weight-shell-transaction (- (- b r) 1) (- (- a b) 1) (- (- n a) 1) request envs outs)))
  :hints (("Goal"
           :use fq468-g50-embedding-reply-selects-the-earlier-request-and-its-queue-windows
           :in-theory (e/d (fq468-embedding-reply-epoch fq468-weight-shell-transaction)
                           (fq468-clock fq468-model-accounting-release-fsm-constraints fq468-outputs fq468-after-clocks
                            fq468-auth-transfer-offset fq468-auth-transfer-count fq468-q2-admission-offset fq468-q2-accepted
                            fq468-q2-reset-release-clock fq468-q2-live-clock fq468-q2-window fq468-q2-admitted-record-retires
                            fq468-embedding-reader-request-clock fq468-shell-request-origin-clock fq468-shell-response-origin-clock
                            fq468-shell-service-request-clock fq468-shell-service-response-clock fq468-owner-request-reaches-response-head
                            fq468-embedding-reader-reply-clock fq468-weight-word-input-clock fq468-auth-healthy-queue-clock
                            fq468-model-alignment-window))
           :do-not-induct t))
  :rule-classes nil)
