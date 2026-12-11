(in-package "SV")
(include-book "source-sampled-parked-reply-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-terminal-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-arithmetic-frame-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(local (defthmd s03-an-active-sampler-tape-leaves-an-eight-bit-cache-count-and-room-for-the-committed-token
  (implies (s03-related-active-sampler-state-p prior edge ghost sampled cursor)
    (and (unsigned-byte-p 8 (len (acl2::tp-get :tape sampled)))
         (<= (len (acl2::tp-get :tape sampled)) 128)))
  :hints (("Goal"
           :in-theory (e/d (s03-related-active-sampler-state-p s03-active-sampler-command-history-state-p
                            unsigned-byte-p integer-range-p)
                           (acl2::tp-get s03-service-sampler-state))
           :do-not-induct t))))

(local (defthmd s03-a-128-token-tape-plus-one-token-fits-the-reply-tape-capacity
  (implies (<= (len tape) 128)
    (<= (len (append tape (list token))) 129))
  :hints (("Goal" :in-theory (enable len) :do-not-induct t))))

(make-event
  (b* ((rom 'acl2::*s14-trained-rom*)
       (observer '(s03-observe-sampled-source-edge prior pins edge ghost))
       (cycle `(acl2::ts-cycle pins edge ,rom sampled))
       (next `(mv-nth 0 ,observer)) (owner `(mv-nth 2 ,observer)) (ref `(mv-nth 0 ,cycle))
       (tape '(acl2::tp-get :tape sampled))
       (ram '(acl2::tp-get :ram sampled))
       (choice '(if (acl2::ts-cdf-cross-p (acl2::tp-get :prefix sampled)
                                        (acl2::tp-get :row-data sampled) (acl2::tp-get :target sampled))
                    511 (acl2::tp-get :selected sampled)))
       (tx '(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
              (s03-reference-transmit-word (s03-transmit-command (mv-nth 1 (s03-trained-work-edge prior pins))))))
       (base `((equal (car pins) 1) (bitp (cadr pins))
               (s03-related-active-sampler-state-p prior edge ghost sampled cursor)
               (equal (s03-saved-local-sampler-clock-budget (s03-service-sampler-state prior)) 1)
               (not (acl2::s03-sampled-reference-receives-clear-p sampled))
               (true-listp ,tape)
               (acl2::m5d-agree acl2::*m5d-head-writes* ,ram (acl2::m5d-full-ram ,rom ,tape))
               (s03-idle-cache-matches-reference-p (len ,tape) prior ,ram))))
    `(progn
       (defthmd stories260k-fit03-the-released-last-sampler-clock-establishes-the-related-reply-and-reusable-cache
         (implies (and ,@base)
           (and (s03-related-parked-reply-state-p ,next ,owner ,ref ,tx ,rom)
                (equal (acl2::tp-get :tape ,ref) (append ,tape (list ,choice)))
                (equal (acl2::tp-get :tx ,ref) (list (acl2::tp-frame #x5a #x81 ,choice) 0))
                (equal (acl2::tp-get :rng ,ref) (acl2::ts-advance (acl2::tp-get :rng sampled)))))
         :hints (("Goal"
                  :use (stories260k-fit03-the-related-released-commit-enters-the-parked-command-state-for-the-next-clock
                        stories260k-fit03-the-related-last-crossing-keeps-the-ready-physical-and-reference-cache-for-the-next-request
                        s03-the-related-final-crossing-has-the-typed-reference-terminal-arguments
                        s03-an-active-sampler-tape-leaves-an-eight-bit-cache-count-and-room-for-the-committed-token
                        (:instance s03-a-128-token-tape-plus-one-token-fits-the-reply-tape-capacity
                                   (tape ,tape) (token ,choice))
                        (:instance acl2::s03-the-released-reference-terminal-pin-clock-starts-the-token-frame-and-saves-the-new-state
                                   (acl2::pins pins) (acl2::edge edge) (acl2::rom ,rom) (acl2::sampled sampled)))
                  :in-theory (union-theories '(s03-related-parked-reply-state-p s03-trained-work-edge
                                               acl2::len-of-append nfix len (:e unsigned-byte-p)
                                               (:e binary-+) (:e <) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t)))
       (defthmd stories260k-fit03-a-released-last-sampler-clock-selecting-the-fresh-token-matches-the-observed-commit-and-parks
         (implies (and ,@base
                       (equal (car (acl2::ts-fresh-sample ,rom ,tape (acl2::tp-get :rng sampled))) ,choice))
           (and (s03-source-and-reference-clocks-agree-p (list pins) prior edge ghost ,rom sampled)
                (s03-related-parked-reply-state-p ,next ,owner ,ref ,tx ,rom)))
         :hints (("Goal"
                  :use (stories260k-fit03-the-released-last-sampler-clock-establishes-the-related-reply-and-reusable-cache
                        stories260k-fit03-a-related-terminal-pin-matches-the-full-commit-record-and-starts-the-reference-uart-frame
                        (:instance s03-one-matching-arithmetic-record-is-agreement-on-that-single-physical-pin
                                   (pin pins)))
                  :in-theory (union-theories '((:e acl2::stories260k-fixed-rom) s03-trained-work-edge)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
