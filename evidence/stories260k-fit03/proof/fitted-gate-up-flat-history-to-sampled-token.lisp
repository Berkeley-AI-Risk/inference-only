; Connect one contiguous history for the gate, up and activation instructions to the trained fifth-layer sampled token.
(in-package "SV")
(include-book "fitted-gate-up-flat-projection-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-pair-activation-domain
 (implies (unsigned-byte-p 7 pos) (and (ts-matrix-site-p 68 0 0 4 pos pos) (ts-fk-site-p 0 4 pos pos)))
 :hints (("Goal" :in-theory (enable ts-matrix-site-p ts-matrix-columns ts-matrix-row-count ts-fk-site-p)))))
(local (defthmd ts-pair-activation-entry
 (implies (and (ts-fk-site-p 0 ell pos limit)
       (ts-matrix-aligned-p 75 0 0 0 ell pos limit (ts-mp-env-at 0 pins prior))
       (ts-exp-matches-p (ts-mp-env-at 0 pins prior)) (ts-ff-frame-aux-p prior))
   (ts-fi-entry-p 0 ell pos limit pins prior))
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(ts-fi-entry-p ts-fk-start-p ts-fk-aligned-p ts-fk-coordinate ts-matrix-aligned-p ts-matrix-coordinate
       ts-ff-frame-aux-p ts-mp-env-at ts-ff-frame-the-sum-operand-reads-only-the-starting-register
       ts-fp-the-safe-flag-predicate-reads-only-prior-registers (:e ts-fk-age) (:e ts-fk-pc)
       (:e zp) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))


(defthmd ts-pair-258688-gate-up-and-activation-clocks-through-sampling-commit-the-trained-token
 (let* ((rom (acl2::stories260k-fixed-rom)) (input (ts-fj-layer-state 32 4 pos ram tape))
        (activated (ts-mp-state-at 258688 pins prior))
        (before (ts-fj-layer-state 39 4 pos ram tape))
        (cleared (ts-sscan-finish 64 zeros activated)) (products (ts-wv-after 64 0 86 4 before tape rows cleared))
        (scaled (ts-pr-after 64 scales products)) (after (ts-pv-after 64 records scaled))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram rom tape))
        (root-pins (ts-rad-window-pins read hold issue digits terminal held store))
        (frame (ts-ret-after 64 gains (ts-join-after-root clear chunks scale root-pins after)))
        (cross (ts-head-arithmetic-slot-env 1023 cdf-pins
            (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))
        (words (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))
        (scores (ts-head-maximum-reference-score-vector pos out tape)) (table (car (car (acl2::tp-get :exp rom)))))
 (implies (and (unsigned-byte-p 7 pos) (ts-matrix-aligned-p 67 0 0 0 4 pos pos (ts-mp-env-at 0 pins prior))
     (ts-ff-frame-aux-p prior)
     (ts-head-logit-frame-realizes-reference-normalization-p prior input tape) (ts-ref-x-ram-agrees-p prior input tape)
     (ts-exp-matches-p (ts-mp-env-at 225664 pins prior)) (ts-nc-live-window-p 258688 pins prior)
     (ts-ms-live 64 84 zeros activated) (ts-ms-rows-live 64 86 rows cleared) (ts-sc-live-rows 64 86 scales products)
     (ts-pc-live-rows 64 88 records scaled)
     (ts-pc-head-clock-trace-p clear chunks scale read hold issue digits terminal held store after gains clears head-pins)
     (ts-join-sampling-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words))))))
 :hints (("Goal" :use (ts-pair-activation-domain
       (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 258688) (i 225664))
       (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 225664) (n 33024))
       (:instance ts-scale-one-clear-entry-and-225664-clocks-execute-both-gate-and-up-projections-before-activation (ell 4) (limit pos))
       (:instance ts-pair-activation-entry (ell 4) (limit pos) (pins (nthcdr 225664 pins)) (prior (ts-mp-state-at 225664 pins prior)))
       (:instance ts-ff-the-fifth-layer-gate-and-up-projections-through-sampling-commit-the-trained-token
          (w1 (ts-scale-pass pins)) (w3 (ts-scale-pass (nthcdr 112832 pins))) (pins (nthcdr 225664 pins))))
    :in-theory (union-theories '(ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
       ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
