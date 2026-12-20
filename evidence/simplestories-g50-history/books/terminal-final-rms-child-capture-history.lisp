(in-package "SV")

(include-book "terminal-final-rms-input-schedule" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-final-rms-child-capture-position (row k outs)
  (and (natp row) (<= row 256)
       (equal (qfn-rows-at k outs) 256)
       (equal (qfn-job-at k outs) 0)
       (equal (qfn-layer-at k outs) 5)
       (equal (qfn-cap-at k outs) (if (equal row 256) 255 row))
       (equal (qfn-state-at k outs) (if (equal row 256) (acl2::nrm-select-read) (acl2::nrm-capture)))
       (equal (qfn-fault-at k outs) 0)))

(defund fq468-final-rms-child-capture-clock (take row k envs outs)
  (and (booleanp take)
       (qfn-physical-clock k envs outs)
       (qfn-regs-ok-at k outs) (qfn-signals-ok-at k envs outs) (qfn-range-at k outs)
       (equal (qfn-i-reset-n-at k outs) 1)
       (equal (qfn-h-clear-at k outs) 0)
       (equal (qfn-h-upfault-at k outs) 0)
       (equal (qfn-h-startv-at k outs) 0)
       (< (qfn-cycles-at k outs) 1999999)
       (equal (qfn-h-inv-at k outs) (if take 1 0))
       (implies take
                (and (equal (qfn-h-inidx-at k outs) row)
                     (equal (qfn-h-inlast-at k outs) (if (equal row 255) 1 0))))))

(defthm fq468-g50-final-rms-child-start-opens-the-empty-layer-five-capture
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (and (qfh-accepted-start k envs outs)
                  (equal (qfn-h-flayer-at k outs) 5)
                  (equal (qfn-h-inv-at k outs) 0))
             (fq468-final-rms-child-capture-position 0 (+ 2 k) outs)))
  :hints (("Goal"
           :use qfn-cycle-follows-the-model
           :in-theory (e/d (qfh-accepted-start fq468-final-rms-child-capture-position
                            qfn-model-state-at qfn-model-input-at qfn-release-at
                            acl2::nrm-start-ready acl2::nrm-live acl2::nrm-cycle acl2::nrm-next
                            acl2::nrm-control-next acl2::nrm-rows-for-job nthcdr)
                           (fsm-eval g50-candidate-board-fsm qfn-physical-clock
                            qfn-regs-ok-at qfn-signals-ok-at qfn-range-at
                            acl2::nrm-state-p acl2::nrm-input-p acl2::nrm-input-ready
                            acl2::nrm-result-valid acl2::nrm-done-valid acl2::nrm-busy
                            acl2::nrm-mem-next acl2::nrm-rd-next acl2::nrm-shift-next
                            acl2::nrm-reset-state acl2::nrm-selected-raw acl2::nrm-selected-source
                            acl2::nrm-last-row acl2::nrm-shift-fire acl2::nrm-record-write logext))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-final-rms-child-capture-advances-only-on-its-ordered-input
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (and (natp k) (< row 256)
                  (fq468-final-rms-child-capture-position row k outs)
                  (fq468-final-rms-child-capture-clock take row k envs outs))
             (and (equal (qfn-o-inrdy-at k outs) 1)
                  (equal (fq468-final-rms-normalizer-takes-input k outs) take)
                  (fq468-final-rms-child-capture-position
                   (+ row (if take 1 0)) (+ 2 k) outs))))
  :hints (("Goal"
           :use qfn-cycle-follows-the-model
           :in-theory (e/d (fq468-final-rms-child-capture-position fq468-final-rms-child-capture-clock
                            fq468-final-rms-normalizer-takes-input qfn-model-state-at qfn-model-input-at qfn-release-at
                            acl2::nrm-input-ready acl2::nrm-live acl2::nrm-cycle acl2::nrm-next
                            acl2::nrm-control-next acl2::nrm-record-write acl2::nrm-last-row
                            unsigned-byte-p integer-range-p nthcdr)
                           (fsm-eval g50-candidate-board-fsm qfn-physical-clock
                            qfn-regs-ok-at qfn-signals-ok-at qfn-range-at
                            acl2::nrm-state-p acl2::nrm-input-p acl2::nrm-start-ready
                            acl2::nrm-result-valid acl2::nrm-done-valid acl2::nrm-busy
                            acl2::nrm-mem-next acl2::nrm-rd-next acl2::nrm-shift-next
                            acl2::nrm-reset-state acl2::nrm-selected-raw acl2::nrm-selected-source
                            acl2::nrm-shift-fire logext loghead))
           :do-not-induct t))
  :rule-classes nil)
