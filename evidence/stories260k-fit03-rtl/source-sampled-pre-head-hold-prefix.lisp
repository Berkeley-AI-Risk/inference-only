(in-package "SV")
(include-book "source-sampled-pre-head-hold-service-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-history-prefix-projections"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "source-sampled-pre-head-iterative-issue-words"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun s03-sampled-hold-frame-step (pin frame)
  (b* (((list source edge ghost sampled greedy shadow dirty tx-cursor) frame)
       (rom (acl2::stories260k-fixed-rom))
       ((mv next & next-ghost) (s03-observe-sampled-source-edge source pin edge ghost))
       ((mv next-sampled & &) (acl2::ts-cycle pin edge rom sampled))
       ((mv next-greedy & &) (acl2::tp-engine rom greedy))
       (cache (acl2::m5d-cache-shadow-step rom greedy shadow dirty))
       ((mv & pre &) (s03-trained-work-edge source pin))
       (next-tx-cursor (s14-uart-ghost-next (s03-saved-transmitter source) tx-cursor
                                           (s03-reference-transmit-word (s03-transmit-command pre)))))
    (list next (1+ (nfix edge)) next-ghost next-sampled next-greedy
          (car cache) (cadr cache) next-tx-cursor)))

(defun s03-sampled-hold-frame-after-pins (pins frame)
  (if (endp pins) frame
    (s03-sampled-hold-frame-after-pins (cdr pins) (s03-sampled-hold-frame-step (car pins) frame))))

(defund s03-matched-sampled-hold-frame-p (frame cursor tail marks idle)
  (b* (((list prior & ghost sampled greedy shadow dirty tx-cursor) frame)
       ((list & & pc age & & & & pos &) cursor)
       (rom (acl2::stories260k-fixed-rom))
       (code (car (s14-progress-decode pc pos)))
       (engine (if (equal code 11) :root :divider))
       (other (if (equal engine :root) :divider :root))
       (words (s03-sampled-iterative-operand-words (acl2::s03-sampled-decoded-transaction rom sampled)))
       (x (car words))
       (d (cadr words)))
    (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
         (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
         (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
         (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
         (s03-typed-sampler-registers-p (s03-service-sampler-state prior))
         (equal (car (s03-service-sampler-state prior)) 0)
         (equal (car ghost) (acl2::tp-get :owner sampled))
         (not (acl2::tp-get :tx sampled))
         (s14-rxp (s03-receiver-state prior))
         (equal (s14-rx-decode (s03-receiver-state prior)) (acl2::tp-get :rx sampled))
         (s03-saved-transmit-state-matches-reference-p prior tx-cursor nil)
         (if (member-equal code '(9 11))
             (and (s03-typed-idle-engine-p engine idle)
                  (s03-typed-idle-engine-p other (s03-iterative-engine-saved other prior))
                  (s03-iterative-slot-operand-domain-p engine x d)
                  (equal (s03-iterative-engine-saved engine prior)
                         (s03-iterative-slot-registers engine age x d idle)))
           (and (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior)))))))

; The packet premise is measured on the actual released pin, using the
; physical timeout register. A working core has no completed token yet.
(defund s03-sampled-hold-clock-released-with-matched-header-p (pin frame)
  (b* (((list prior & & sampled) frame)
       ((mv & pre &) (s03-configured-source-edge prior pin (s260-source-configuration)))
       (header (s03-measured-paths *s03-packet-inputs* pre))
       (wait (nth 9 header))
       (partial (acl2::tp-get :partial sampled)))
    (and (equal (car pin) 1) (bitp (cadr pin))
         (not (acl2::s03-sampled-reference-receives-clear-p sampled))
         (s03-physical-packet-header-state-p pre partial wait (len (acl2::tp-get :tape sampled)) 1 0 0 0)
         (implies (equal (cadr partial) 3) (equal wait (acl2::tp-get :wait sampled))))))

(defun s03-sampled-hold-prefix-released-with-matched-headers-p (pins frame)
  (or (endp pins)
      (and (s03-sampled-hold-clock-released-with-matched-header-p (car pins) frame)
           (s03-sampled-hold-prefix-released-with-matched-headers-p (cdr pins)
             (s03-sampled-hold-frame-step (car pins) frame)))))

(local (defthmd s03-the-hold-frame-observer-uses-the-same-successor-as-the-work-clock
  (equal (mv-nth 0 (s03-observe-sampled-source-edge prior pin edge ghost))
         (mv-nth 0 (s03-trained-work-edge prior pin)))
  :hints (("Goal"
           :use ((:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx
                            (pins pin)))
           :in-theory (theory 'minimal-theory)))))

(local (defthmd s03-a-matched-released-hold-frame-advances-and-matches-its-one-clock-record
  (b* (((list prior edge ghost sampled) frame)
       ((mv & record &) (s03-observe-sampled-source-edge prior pin edge ghost))
       (rom (acl2::stories260k-fixed-rom))
       ((mv sampled-next events commit) (acl2::ts-cycle pin edge rom sampled))
       (code (car (s14-progress-decode pc pos))))
    (implies (and (s03-matched-sampled-hold-frame-p frame (list 1 0 pc age i j k ell pos limit) tail marks idle)
                  (s03-sampled-hold-clock-released-with-matched-header-p pin frame)
                  (natp age) (<= 3 age) (< age (if (member-equal code '(9 11)) 127 7)))
      (and (s03-sampled-clock-record-agrees-p rom record sampled-next events commit)
           (s03-matched-sampled-hold-frame-p (s03-sampled-hold-frame-step pin frame)
             (list 1 0 pc (1+ age) i j k ell pos limit) tail marks idle))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-every-released-pre-head-hold-matches-and-advances-the-complete-active-service-state
                            (prior (car frame)) (edge (cadr frame)) (ghost (caddr frame)) (sampled (cadddr frame))
                            (greedy (car (cddddr frame))) (shadow (cadr (cddddr frame)))
                            (dirty (caddr (cddddr frame))) (tx-cursor (cadddr (cddddr frame)))
                            (winner 0)
                            (physical-wait (nth 9 (s03-measured-paths *s03-packet-inputs*
                                             (mv-nth 1 (s03-configured-source-edge (car frame) pin (s260-source-configuration))))))
                            (x (car (s03-sampled-iterative-operand-words
                                      (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) (cadddr frame)))))
                            (d (cadr (s03-sampled-iterative-operand-words
                                       (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) (cadddr frame))))))
                 (:instance s03-the-hold-frame-observer-uses-the-same-successor-as-the-work-clock
                            (prior (car frame)) (edge (cadr frame)) (ghost (caddr frame))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-matched-sampled-hold-frame-p s03-sampled-hold-frame-step
                                          s03-sampled-hold-clock-released-with-matched-header-p s03-trained-work-edge
                                          car-cons cdr-cons (:e zp) (:e binary-+) (:e equal) (:e <))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-first-four-hold-frame-fields-are-the-paired-observer-step
  (b* (((list source edge ghost reference) frame)
       (rom (acl2::stories260k-fixed-rom))
       ((mv next & ghost-next) (s03-observe-sampled-source-edge source pin edge ghost))
       ((mv reference-next & &) (acl2::ts-cycle pin edge rom reference))
       ((list framed-source framed-edge framed-ghost framed-reference) (s03-sampled-hold-frame-step pin frame)))
    (and (equal framed-source next) (equal framed-edge (1+ (nfix edge)))
         (equal framed-ghost ghost-next) (equal framed-reference reference-next)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampled-hold-frame-step car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defun s03-induct-over-matched-sampled-hold-prefix (pins frame age)
  (if (endp pins) (list frame age)
    (s03-induct-over-matched-sampled-hold-prefix (cdr pins) (s03-sampled-hold-frame-step (car pins) frame)
                                               (1+ age)))))

(local (defthmd s03-a-nonempty-sampled-hold-prefix-advances-before-the-terminal-age
  (implies (and (consp pins) (natp age) (<= 3 age) (<= (+ age (len pins)) terminal-age))
    (and (< age terminal-age) (natp (1+ age)) (<= 3 (1+ age))
         (equal (+ (1+ age) (len (cdr pins))) (+ age (len pins)))))
  :hints (("Goal" :in-theory (enable len) :do-not-induct t))))

(local (defthm s03-an-empty-hold-prefix-adds-zero-to-the-natural-age
  (implies (natp age) (equal (+ age 0) age))))

(defthmd stories260k-fit03-every-released-hold-prefix-matches-the-sampled-service-and-reaches-its-exact-age
  (b* (((list prior edge ghost sampled & & & &) frame)
       (rom (acl2::stories260k-fixed-rom))
       (last-age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (terminal (list 1 0 pc (+ age (len pins)) i j k ell pos limit)))
    (implies (and (s03-matched-sampled-hold-frame-p frame cursor tail marks idle)
                  (natp age) (<= 3 age) (<= (+ age (len pins)) last-age)
                  (s03-sampled-hold-prefix-released-with-matched-headers-p pins frame))
      (and (s03-source-and-reference-clocks-agree-p pins prior edge ghost rom sampled)
           (s03-matched-sampled-hold-frame-p (s03-sampled-hold-frame-after-pins pins frame) terminal tail marks idle))))
  :hints (("Goal"
           :induct (s03-induct-over-matched-sampled-hold-prefix pins frame age)
           :in-theory (union-theories '(s03-sampled-hold-prefix-released-with-matched-headers-p
                                        s03-sampled-hold-frame-after-pins s03-source-and-reference-clocks-agree-p
                                        (:induction s03-induct-over-matched-sampled-hold-prefix)
                                        s03-an-empty-hold-prefix-adds-zero-to-the-natural-age
                                        len endp car-cons cdr-cons (:e binary-+) (:e equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance s03-a-matched-released-hold-frame-advances-and-matches-its-one-clock-record
                            (pin (car pins)))
                 (:instance s03-the-first-four-hold-frame-fields-are-the-paired-observer-step (pin (car pins)))
                 (:instance s03-a-nonempty-sampled-hold-prefix-advances-before-the-terminal-age
                            (terminal-age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)))))))
