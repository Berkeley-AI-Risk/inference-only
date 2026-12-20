(in-package "SV")

(include-book "projection-native-ranked-dot" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-native-scale-image-issue" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-native-issued-exponent" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defmacro fq468-native-projection-issued-tile-clocks (tile n k row issue envs outs)
  (let* ((index (str::natstr tile))
         (contact-stem (concatenate 'string "FQ468-G50-PROJECTION-TILE-" index "-CONTACTS-"))
         (bank-stem (concatenate 'string "FQ468-G50-PROJECTION-DOT-TILE-" index "-PORTS-"))
         (contacts (intern-in-package-of-symbol (concatenate 'string contact-stem "FSM-OUTPUT-MAP") 'fq468))
         (constraints (intern-in-package-of-symbol (concatenate 'string contact-stem "FSM-CONSTRAINTS") 'fq468))
         (bank (intern-in-package-of-symbol (concatenate 'string bank-stem "FSM-OUTPUT-MAP") 'fq468))
         (bank-constraints (intern-in-package-of-symbol (concatenate 'string bank-stem "FSM-CONSTRAINTS") 'fq468)))
    `(and (fq468-native-projection-retirement-inputs ,tile ,n ,k ,envs ,outs)
          (fq468-projection-native-parent-window ,n (,contacts) (,constraints) ,k ,envs ,outs)
          (fq468-projection-native-accumulator-window ,n ,k ,row (,bank) (,bank-constraints) ,envs ,outs)
          (fq468-clock (,bank-constraints) ,issue ,envs ,outs))))

(defund fq468-projection-native-ranked-dot-issue-p (n k terminal lanes envs outs)
  (let* ((issue (+ k (* 2 n)))
         (map (fq468-projection-tile-issue-edge-fsm-output-map))
         (ordinal (fq468-projection-tile-pin 'ordinal-seen map issue outs))
         (row (loghead 4 ordinal)))
    (and (natp n) (< (+ terminal 18) n)
         (fq468-projection-native-ranked-terminal k terminal 256 envs outs)
         (fq468-projection-native-closed-column-suffix n (+ 1 terminal) lanes k envs outs)
         (fq468-projection-native-pause-window n k envs outs)
         (fq468-projection-native-drain-window n k envs outs)
         (equal (fq468-projection-tile-pin 'issue-seen map issue outs) 1)
         (unsigned-byte-p 6 ordinal)
         (case (logtail 4 ordinal)
           (0 (fq468-native-projection-issued-tile-clocks 0 n k row issue envs outs))
           (1 (fq468-native-projection-issued-tile-clocks 1 n k row issue envs outs))
           (2 (fq468-native-projection-issued-tile-clocks 2 n k row issue envs outs))
           (3 (fq468-native-projection-issued-tile-clocks 3 n k row issue envs outs))
           (otherwise nil)))))

(defthm fq468-g50-native-ranked-issue-supplies-the-selected-model-dot
  (let* ((outs (fq468-outputs envs initst))
         (issue (+ k (* 2 n)))
         (ordinal (fq468-projection-tile-pin 'ordinal-seen (fq468-projection-tile-issue-edge-fsm-output-map) issue outs))
         (tile (fq468-g50-projection-selected-postscale-view (logtail 4 ordinal))))
    (implies (and (fq468-projection-native-ranked-dot-issue-p n k terminal lanes envs outs)
                  (fq468-projection-parent-operand-window n k (fq468-g50-head-ranked-parent-view) xs stripes outs)
                  (equal (len xs) 256) (equal (len stripes) 256)
                  (true-listp xs) (true-listp stripes) (fq468-projection-a16-list-p xs))
             (equal (logext 35 (fq468-projection-tile-pin 'dot-seen tile (+ 2 issue) outs))
                    (acl2::ssv-dot xs stripes ordinal))))
  :hints (("Goal"
           :use (fq468-g50-projection-tile-0-complete-ranked-engine-epoch-supplies-the-issued-model-dot
                 fq468-g50-projection-tile-1-complete-ranked-engine-epoch-supplies-the-issued-model-dot
                 fq468-g50-projection-tile-2-complete-ranked-engine-epoch-supplies-the-issued-model-dot
                 fq468-g50-projection-tile-3-complete-ranked-engine-epoch-supplies-the-issued-model-dot)
           :in-theory (e/d (fq468-projection-native-ranked-dot-issue-p fq468-g50-projection-selected-postscale-view)
                           (fq468-outputs fq468-projection-tile-pin logext loghead logtail acl2::ssv-dot
                            fq468-projection-native-ranked-terminal fq468-projection-native-closed-column-suffix
                            fq468-projection-native-pause-window fq468-projection-native-drain-window
                            fq468-projection-native-retirement-window fq468-projection-native-parent-window
                            fq468-projection-native-accumulator-window fq468-projection-parent-operand-window
                            fq468-clock fq468-projection-a16-list-p unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-ranked-dot-and-authenticated-metadata-compose-at-the-physical-scale-issue
  (let* ((outs (fq468-outputs envs initst))
         (issue (+ k (* 2 n)))
         (meta (acl2::ssv-region image base 8))
         (record (fq468-projection-scale-issued-data (fq468-g50-projection-native-postscale-view)
                                                     (fq468-g50-projection-native-scale-tiles) issue outs)))
    (implies (and (fq468-projection-native-ranked-dot-issue-p n k terminal lanes envs outs)
                  (fq468-projection-parent-operand-window n k (fq468-g50-head-ranked-parent-view) xs stripes outs)
                  (equal (len xs) 256) (equal (len stripes) 256)
                  (true-listp xs) (true-listp stripes) (fq468-projection-a16-list-p xs)
                  (fq468-projection-issued-metadata-witness-p
                   metadata-age metadata-start base issued returned group lanes header-ages tile-ages tile-k issue input-exp envs outs image))
             (fq468-projection-scale-model-input record xs stripes meta input-exp)))
  :hints (("Goal"
           :use (fq468-g50-native-ranked-issue-supplies-the-selected-model-dot
                 (:instance fq468-g50-authenticated-metadata-witness-establishes-the-model-exponent-range
                            (n metadata-age) (k metadata-start) (issue (+ k (* 2 n))))
                 (:instance fq468-g50-image-metadata-and-modeled-dot-supply-the-issued-scale-record
                            (n metadata-age) (k metadata-start) (issue (+ k (* 2 n)))))
           :in-theory (disable fq468-outputs fq468-projection-native-ranked-dot-issue-p
                               fq468-projection-issued-metadata-witness-p fq468-projection-parent-operand-window
                               fq468-projection-scale-issued-data fq468-projection-scale-model-input
                               fq468-projection-tile-pin fq468-projection-a16-list-p loghead logtail logext
                               acl2::ssv-dot acl2::ssv-region acl2::ssv-meta-exponent)
           :do-not-induct t))
  :rule-classes nil)
