(in-package "SV")

(include-book "projection-tile-contacts-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-native-signed-product" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-issued-dot-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defmacro fq468-prove-projection-tile-product-feeds-accumulator (tile)
  (let* ((id (str::natstr tile))
         (product-stem (concatenate 'string "FQ468-G50-PROJECTION-PRODUCT-TILE-" id "-"))
         (tile-stem (concatenate 'string "FQ468-G50-PROJECTION-TILE-" id "-"))
         (bank-stem (concatenate 'string "FQ468-G50-PROJECTION-DOT-TILE-" id "-"))
         (product-view (intern-in-package-of-symbol
                         (concatenate 'string product-stem "PORTS-FSM-OUTPUT-MAP") 'fq468))
         (clock-constraints (intern-in-package-of-symbol
                              (concatenate 'string product-stem "PORTS-FSM-CONSTRAINTS") 'fq468))
         (product-edge (intern-in-package-of-symbol
                         (concatenate 'string product-stem "CAPTURES-THE-PRODUCT-WORD") 'fq468))
         (contact-view (intern-in-package-of-symbol
                         (concatenate 'string tile-stem "CONTACTS-FSM-OUTPUT-MAP") 'fq468))
         (bank-view (intern-in-package-of-symbol
                      (concatenate 'string bank-stem "PORTS-FSM-OUTPUT-MAP") 'fq468))
         (alias (intern-in-package-of-symbol (concatenate 'string product-stem "CONTACTS") 'fq468))
         (wired (intern-in-package-of-symbol (concatenate 'string product-stem "REACHES-THE-ACCUMULATOR") 'fq468))
         (outs '(fq468-outputs envs initst))
         (activation `(fq468-projection-tile-pin 'saved-act-seen (,contact-view) k ,outs))
         (weight `(fq468-projection-tile-pin 'saved-w-seen (,contact-view) k ,outs)))
    `(progn
       (local (defthm ,alias
         (let ((product (,product-view)) (contact (,contact-view)) (bank (,bank-view)))
           (and (equal (cadr (hons-get 'valid-seen product)) (cadr (hons-get 'op-valid-seen contact)))
                (equal (cadr (hons-get 'activation-seen product)) (cadr (hons-get 'saved-act-seen contact)))
                (equal (cadr (hons-get 'weight-seen product)) (cadr (hons-get 'saved-w-seen contact)))
                (equal (cadr (hons-get 'next-product product)) (cadr (hons-get 'product-seen bank)))))
         :hints (("Goal" :in-theory (enable ,product-view ,contact-view ,bank-view)))
         :rule-classes nil))
       (defthm ,wired
         (let ((outs ,outs))
           (implies (and (fq468-clock (,clock-constraints) k envs outs)
                         (equal (fq468-projection-tile-pin 'op-valid-seen (,contact-view) k outs) 1)
                         (unsigned-byte-p 16 ,activation) (unsigned-byte-p 10 ,weight))
                    (equal (fq468-projection-tile-pin 'product-seen (,bank-view) (+ 2 k) outs)
                           (loghead 26 (* (logext 16 ,activation) (logext 10 ,weight))))))
         :hints (("Goal"
                  :use (,alias (:instance ,product-edge (base-cycle k) (base-cycle+2 (+ 2 k)))
                        (:instance fq468-projection-circuit-product-word-is-the-signed-product
                                   (activation ,activation) (weight ,weight)))
                  :in-theory (e/d (fq468-outputs fq468-clock fq468-projection-tile-pin)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take fix logext loghead
                                   fq468-projection-native-product-word
                                   lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
                  :do-not-induct t))
         :rule-classes nil))))

(fq468-prove-projection-tile-product-feeds-accumulator 0)
(fq468-prove-projection-tile-product-feeds-accumulator 1)
(fq468-prove-projection-tile-product-feeds-accumulator 2)
(fq468-prove-projection-tile-product-feeds-accumulator 3)
