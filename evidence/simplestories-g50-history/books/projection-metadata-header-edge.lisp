(in-package "SV")

(include-book "projection-metadata-reader-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-metadata-storage" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-projection-metadata-header-view ()
  (let* ((path "u_machine.u_machine.u_six_layers.u_datapath.u_projection.")
         (stream (concatenate 'string path "u_group_stream."))
         (adapter (concatenate 'string path "u_shared_engine."))
         (engine (concatenate 'string adapter "u_engine.")))
    `(defsvtv$ fq468-projection-metadata-header-edge :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string stream "reset_n") reset :cond reset-c :output reset-seen)
          (,(concatenate 'string stream "metadata_transfer") write :cond write-c :output write-seen)
          (,(concatenate 'string stream "metadata_count_q") write-lane :cond wl-c :output write-row-seen)
          (,(concatenate 'string stream "meta_exponent") exponent :cond ex-c :output write-exponent)
          (,(concatenate 'string stream "meta_multiplier") multiplier :cond mu-c :output write-multiplier)
          (,(concatenate 'string stream "row_exponent_q") ex-bank :cond eb-c :output exponent-bank)
          (,(concatenate 'string stream "row_multiplier_q") mu-bank :cond mb-c :output multiplier-bank)
          (,(concatenate 'string stream "group_valid_o") valid :cond valid-c :output header-valid)
          (,(concatenate 'string stream "valid_lanes_q") lanes :cond lanes-c :output stream-lanes)
          (,(concatenate 'string adapter "group_row_exponent_i") published-exponents :cond he-c :output parent-exponents)
          (,(concatenate 'string adapter "group_row_multiplier_i") published-multipliers :cond hm-c :output parent-multipliers)
          (,(concatenate 'string adapter "metadata_lane_q") read-lane :cond rl-c :output parent-lane)
          (,(concatenate 'string adapter "state_q") adapter-phase :cond ap-c :output adapter-phase-seen)
          (,(concatenate 'string adapter "valid_lanes_q") adapter-lanes :cond al-c :output adapter-lanes-seen)
          (,(concatenate 'string adapter "model_locked_i") locked :cond lock-c :output locked-seen)
          (,(concatenate 'string adapter "upstream_fail_closed_i") upstream :cond up-c :output upstream-seen)
          (,(concatenate 'string adapter "fail_q") failed :cond fail-c :output failed-seen)
          (,(concatenate 'string adapter "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string adapter "engine_metadata_ready") scalar-ready :cond sr-c :output scalar-ready-seen)
          (,(concatenate 'string engine "metadata_fire") meta-fire :cond mf-c :output engine-meta-fire)
          (,(concatenate 'string engine "metadata_error") meta-error :cond me-c :output engine-meta-error)
          (,(concatenate 'string engine "metadata_count_q") meta-count :cond mc-c :output engine-meta-count)
          (,(concatenate 'string engine "activation_exponent_q") act-exp :cond ae-c :output engine-act-exp)
          (,(concatenate 'string engine "metadata_exponent_i") meta-exp :cond mx-c :output engine-meta-exp))
         :outputs
         ((,(concatenate 'string stream "group_row_exponent_o") header-exponents)
          (,(concatenate 'string stream "group_row_multiplier_o") header-multipliers)
          (,(concatenate 'string adapter "metadata_is_last") parent-last)
          (,(concatenate 'string adapter "engine_metadata_valid") scalar-valid-seen)
          (,(concatenate 'string adapter "selected_metadata_exponent") selected-exp)
          (,(concatenate 'string engine "metadata_multiplier_i") selected-multiplier)
          (,(concatenate 'string adapter "group_ready_o") group-ready)
          (,(concatenate 'string engine "g_tile[0].u_tile.metadata_write_i") tile0-write)
          (,(concatenate 'string engine "g_tile[1].u_tile.metadata_write_i") tile1-write)
          (,(concatenate 'string engine "g_tile[2].u_tile.metadata_write_i") tile2-write)
          (,(concatenate 'string engine "g_tile[3].u_tile.metadata_write_i") tile3-write)
          (,(concatenate 'string engine "g_tile[0].u_tile.metadata_lane_i") tile-lane)
          (,(concatenate 'string engine "g_tile[0].u_tile.metadata_exponent_i") tile-source-exp)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides
         ((,(concatenate 'string stream "reset_n") rise-reset :cond rr-c :output rise-reset-seen)
          (,(concatenate 'string stream "metadata_transfer") rise-write :cond rw-c :output rise-write-seen)
          (,(concatenate 'string stream "meta_exponent") rise-exponent :cond re-c :output rise-exponent-seen)
          (,(concatenate 'string stream "meta_multiplier") rise-multiplier :cond rm-c :output rise-multiplier-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :outputs ((,(concatenate 'string stream "row_exponent_q") next-ex-bank)
                   (,(concatenate 'string stream "row_multiplier_q") next-mu-bank)))))))

(fq468-define-projection-metadata-header-view)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-projection-metadata-header-data)
 (make-event
  '(def-svtv-refinement fq468-projection-metadata-header-edge fq468-projection-metadata-header-data
    :svtv-spec fq468-projection-metadata-header-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-metadata-header-write-algebra
    :svtv fq468-projection-metadata-header-edge :svtv-spec fq468-projection-metadata-header-spec
    :input-vars () :spec-override-vars () :override-vars (write-lane exponent multiplier)
    :override-var-bindings ((reset 1) (rise-reset 1) (write 1) (rise-write 1)
                            (rise-exponent exponent) (rise-multiplier multiplier))
    :unsigned-byte-hyps t :output-vars (next-ex-bank next-mu-bank)
    :output-parts ((4vec-part-select (* 8 (- 63 write-lane)) 8 next-ex-bank)
                   (4vec-part-select (* 16 (- 63 write-lane)) 16 next-mu-bank))
    :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=) :hyp (< write-lane 64)
    :concl (and (equal (4vec-part-select (* 8 (- 63 write-lane)) 8 next-ex-bank) exponent)
                (equal (4vec-part-select (* 16 (- 63 write-lane)) 16 next-mu-bank) multiplier))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-metadata-stores-the-reader-fields-in-the-header-row
    :svtv-spec-thmname fq468-projection-metadata-header-write-algebra :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-metadata-header-hold-algebra
    :svtv fq468-projection-metadata-header-edge :svtv-spec fq468-projection-metadata-header-spec
    :input-vars () :spec-override-vars () :override-vars (write write-lane)
    :override-var-bindings ((reset 1) (rise-reset 1) (rise-write write)
                            (ex-bank (4vec exp-hi exp-lo)) (mu-bank (4vec mul-hi mul-lo)))
    :lemma-svtv-run-args (:boolvars nil) :unsigned-byte-hyps t :output-vars (next-ex-bank next-mu-bank)
    :output-parts ((4vec-part-select (* 8 (- 63 lane)) 8 next-ex-bank)
                   (4vec-part-select (* 16 (- 63 lane)) 16 next-mu-bank))
    :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
    :hyp (and (unsigned-byte-p 6 lane) (unsigned-byte-p 512 exp-hi) (unsigned-byte-p 512 exp-lo)
              (unsigned-byte-p 1024 mul-hi) (unsigned-byte-p 1024 mul-lo)
              (integerp (4vec-part-select (* 8 (- 63 lane)) 8 (4vec exp-hi exp-lo)))
              (integerp (4vec-part-select (* 16 (- 63 lane)) 16 (4vec mul-hi mul-lo)))
              (or (equal write 0) (not (equal (loghead 6 write-lane) lane))))
    :concl (and (equal (4vec-part-select (* 8 (- 63 lane)) 8 next-ex-bank)
                       (4vec-part-select (* 8 (- 63 lane)) 8 (4vec exp-hi exp-lo)))
                (equal (4vec-part-select (* 16 (- 63 lane)) 16 next-mu-bank)
                       (4vec-part-select (* 16 (- 63 lane)) 16 (4vec mul-hi mul-lo))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-metadata-store-preserves-an-unselected-header-row
    :svtv-spec-thmname fq468-projection-metadata-header-hold-algebra :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-metadata-header-publish-algebra
    :svtv fq468-projection-metadata-header-edge :svtv-spec fq468-projection-metadata-header-spec
    :input-vars () :spec-override-vars () :override-vars (lanes)
    :override-var-bindings ((valid 1) (ex-bank (4vec exp-hi exp-lo)) (mu-bank (4vec mul-hi mul-lo)))
    :lemma-svtv-run-args (:boolvars nil)
    :unsigned-byte-hyps t :output-vars (header-exponents header-multipliers)
    :output-parts ((4vec-part-select (* 8 lane) 8 header-exponents)
                   (4vec-part-select (* 16 lane) 16 header-multipliers))
    :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
    :hyp (and (unsigned-byte-p 6 lane) (unsigned-byte-p 512 exp-hi) (unsigned-byte-p 512 exp-lo)
              (unsigned-byte-p 1024 mul-hi) (unsigned-byte-p 1024 mul-lo)
              (implies (< lane lanes)
                       (and (integerp (4vec-part-select (* 8 (- 63 lane)) 8 (4vec exp-hi exp-lo)))
                            (integerp (4vec-part-select (* 16 (- 63 lane)) 16 (4vec mul-hi mul-lo))))))
    :concl (and (equal (4vec-part-select (* 8 lane) 8 header-exponents)
                       (if (< lane lanes) (4vec-part-select (* 8 (- 63 lane)) 8 (4vec exp-hi exp-lo)) 0))
                (equal (4vec-part-select (* 16 lane) 16 header-multipliers)
                       (if (< lane lanes) (4vec-part-select (* 16 (- 63 lane)) 16 (4vec mul-hi mul-lo)) 0)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-header-publishes-the-stored-row-and-zero-padding
    :svtv-spec-thmname fq468-projection-metadata-header-publish-algebra :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-metadata-adapter-select-algebra
    :svtv fq468-projection-metadata-header-edge :svtv-spec fq468-projection-metadata-header-spec
    :input-vars () :spec-override-vars () :override-vars (read-lane published-exponents published-multipliers)
    :unsigned-byte-hyps t :output-vars (selected-exp selected-multiplier)
    :concl (and (equal selected-exp (loghead 8 (logtail (* 8 read-lane) published-exponents)))
                (equal selected-multiplier (loghead 16 (logtail (* 16 read-lane) published-multipliers))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-adapter-selects-the-header-lane
    :svtv-spec-thmname fq468-projection-metadata-adapter-select-algebra :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-metadata-adapter-accept-algebra
    :svtv fq468-projection-metadata-header-edge :svtv-spec fq468-projection-metadata-header-spec
    :input-vars () :spec-override-vars ()
    :override-vars (adapter-phase valid locked upstream failed clear scalar-ready read-lane adapter-lanes)
    :unsigned-byte-hyps t :output-vars (scalar-valid-seen parent-last group-ready)
    :concl (let ((live (and (equal adapter-phase 1) (equal valid 1) (equal locked 1)
                            (equal upstream 0) (equal failed 0) (equal clear 0)))
                 (last (equal read-lane (loghead 7 (- adapter-lanes 1)))))
             (and (equal scalar-valid-seen (if live 1 0)) (equal parent-last (if last 1 0))
                  (equal group-ready (if (and live last (equal scalar-ready 1)) 1 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-adapter-accepts-the-header-on-the-last-row
    :svtv-spec-thmname fq468-projection-metadata-adapter-accept-algebra :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-metadata-tile-select-algebra
    :svtv fq468-projection-metadata-header-edge :svtv-spec fq468-projection-metadata-header-spec
    :input-vars () :spec-override-vars () :override-vars (meta-fire meta-error meta-count act-exp meta-exp)
    :unsigned-byte-hyps t :output-vars (tile0-write tile1-write tile2-write tile3-write tile-source-exp)
    :hyp (< meta-count 64)
    :concl (let ((tile (logtail 4 meta-count)) (write (and (equal meta-fire 1) (equal meta-error 0))))
             (and (equal tile0-write (if (and write (equal tile 0)) 1 0))
                  (equal tile1-write (if (and write (equal tile 1)) 1 0))
                  (equal tile2-write (if (and write (equal tile 2)) 1 0))
                  (equal tile3-write (if (and write (equal tile 3)) 1 0))
                  (equal tile-source-exp (loghead 8 (+ (logext 8 act-exp) (logext 8 meta-exp) -15)))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-metadata-selects-the-tile-and-source-exponent
    :svtv-spec-thmname fq468-projection-metadata-tile-select-algebra :eliminate-override-vars :all :rule-classes nil)))

(defthm fq468-g50-projection-tile-metadata-lane-follows-the-engine-count
  (let ((view (fq468-projection-metadata-header-edge-fsm-output-map)))
    (equal (cadr (hons-get 'tile-lane view))
           (lhs-concat 4 (cadr (hons-get 'engine-meta-count view)) nil)))
  :hints (("Goal" :in-theory (enable fq468-projection-metadata-header-edge-fsm-output-map)))
  :rule-classes nil)
