(in-package "SV")
(include-book "source-sampled-sampler-cache-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-to-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-command-history-composition"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-sampler-command-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-preterminal-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(make-event
  (b* ((rom 'acl2::*s14-trained-rom*)
       (tape '(acl2::tp-get :tape sampled))
       (ram '(acl2::tp-get :ram sampled))
       (fresh `(acl2::m5d-full-ram ,rom ,tape))
       (left '(s03-saved-local-sampler-clock-budget (s03-service-sampler-state prior)))
       (paired `(s03-source-and-reference-state-after-clocks pins prior edge ghost ,rom sampled))
       (next-ref `(cadddr ,paired))
       (next-tape `(acl2::tp-get :tape ,next-ref))
       (next-ram `(acl2::tp-get :ram ,next-ref)))
    `(defthmd stories260k-fit03-the-preterminal-sampler-handoff-retains-its-reusable-physical-and-reference-cache
       (implies (and (s03-related-active-sampler-state-p prior edge ghost sampled cursor)
                     (acl2::tp-pins-p pins) (< (len pins) ,left)
                     (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p pins edge ,rom sampled)
                     (acl2::m5d-agree acl2::*m5d-head-writes* ,ram ,fresh)
                     (s03-idle-cache-matches-reference-p (len ,tape) prior ,ram))
         (and (equal ,next-tape ,tape)
              (equal ,next-ram ,ram)
              (acl2::m5d-agree acl2::*m5d-head-writes* ,next-ram (acl2::m5d-full-ram ,rom ,next-tape))
              (s03-idle-cache-matches-reference-p (len ,next-tape) (car ,paired) ,next-ram)))
       :hints (("Goal"
                :use ((:instance stories260k-fit03-every-released-preterminal-sampler-prefix-preserves-all-required-physical-cache-bits
                                 (rom ,rom) (cached (len ,tape)) (ram ,ram))
                      (:instance s03-the-observer-and-command-histories-end-at-the-same-physical-clock-boundary
                                 (rom ,rom) (source prior) (reference sampled))
                      (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                 (rom ,rom) (reference sampled))
                      (:instance acl2::s03-the-released-reference-sampler-preserves-the-computed-ram-and-request-fields-for-its-entire-clock-budget
                                 (acl2::pins pins) (acl2::edge edge) (acl2::rom ,rom) (acl2::s sampled) (acl2::field :ram))
                      (:instance acl2::s03-every-released-preterminal-reference-sampler-prefix-keeps-the-tape-seed-generator-and-owner
                                 (acl2::pins pins) (acl2::edge edge) (acl2::rom ,rom) (acl2::s sampled) (acl2::field :tape)))
                :in-theory (union-theories '(s03-related-active-sampler-state-p s03-active-sampler-command-history-state-p
                                             (:e member-equal) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
