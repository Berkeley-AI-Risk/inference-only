(in-package "SV")

(include-book "source-trained-rotary" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-trained-exponential" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s260-trained-tensors () acl2::*s14-trained-rom*)
(defund s260-model-at-bus-address (bank i)
  (acl2::tp-read (s260-address-from-pins bank i) nil (s260-trained-tensors) nil))
(defun s260-model-agrees-with-words (words bank base)
  (if (endp words) t
    (and (equal (car words) (s260-model-at-bus-address bank base))
         (s260-model-agrees-with-words (cdr words) bank (1+ (nfix base))))))
(defthmd s260-model-read-nth
  (implies (and (natp base) (natp i) (< i (len words)) (s260-model-agrees-with-words words bank base))
    (equal (nth i words) (s260-model-at-bus-address bank (+ base i))))
  :hints (("Goal" :induct (list (nth i words) (s260-model-agrees-with-words words bank base))
           :in-theory (enable s260-model-agrees-with-words) :do-not '(generalize fertilize))))
(defthmd s260-model-reads-checked
  (and (s260-model-agrees-with-words (s260-trained-rom-words :weights) :weights 0)
       (s260-model-agrees-with-words (s260-trained-rom-words :rotary) :rotary 0)
       (s260-model-agrees-with-words (s260-trained-rom-words :exp) :exp 0))
  :hints (("Goal" :in-theory (union-theories '((:e s260-model-agrees-with-words) (:e s260-trained-rom-words))
                                            (theory 'minimal-theory)))))
(defthmd s260-all-rom-observer-addresses-select-the-model
  (implies (and (natp i) (or (and (equal bank :weights) (< i 260032)) (and (equal bank :rotary) (< i 1024))
                             (and (equal bank :exp) (< i 4097))))
    (equal (nth i (s260-trained-rom-words bank)) (s260-model-at-bus-address bank i)))
  :hints (("Goal" :use (s260-model-reads-checked s260-logical-rom-order-checked
                (:instance s260-model-read-nth (base 0) (words (s260-trained-rom-words bank))))
           :in-theory (union-theories '(natp (:e natp) acl2::unicity-of-0 fix) (theory 'minimal-theory)))))

(defund s260-reference-rom-row (gate bank addr)
  (if (equal gate 1) (list (list bank (s260-address-from-pins bank addr) (s260-model-at-bus-address bank addr))) nil))
(defthmd s260-positive-exp-observer-word
  (implies (s260-exp-encoded-word-p w) (equal (s260-pin-word w 31 nil) w))
  :hints (("Goal" :in-theory (enable s260-exp-encoded-word-p s260-pin-word 4vec-part-select 4vec-zero-ext 4vec-rsh
                          4vec-shift-core 4vec-p-when-integerp 2vec-p 2vec->val 4vec 4vec->upper 4vec->lower))))
(defthmd s260-rotary-address-units
  (implies (natp i) (and (natp (* 16 i)) (equal (logtail 4 (* 16 i)) i)))
  :hints (("Goal" :in-theory (enable logtail floor natp))))
(defthmd s260-weights-observed-rom-row
  (b* (((mv & pre post) (s260-instrumented-rise prior pins (s260-source-configuration))) (en (s260-core-pin "weight_read" pre)) (addr (s260-core-pin "weight_addr" pre)))
    (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)) (bitp en) (implies (equal en 1) (and (natp addr) (< addr 260032))))
      (equal (s260-observed-lane en :weights (s260-address-from-pins :weights addr) (s260-pin-word (s260-core-pin "weight_q" post) 10 t))
             (s260-reference-rom-row en :weights addr))))
  :hints (("Goal" :cases ((equal (s260-core-pin "weight_read" (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration)))) 1)) :use (stories260k-rtl-observed-weight-fetch-is-the-signed-model-coefficient
             (:instance s260-all-rom-observer-addresses-select-the-model (bank :weights) (i (s260-core-pin "weight_addr" (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration))))))
             )
           :in-theory (union-theories '(s260-reference-rom-row s260-observed-lane s260-rotary-address-units
                   s260-positive-exp-observer-word bitp natp cons-equal car-cons cdr-cons (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-rotary-observed-rom-row
  (b* (((mv & pre post) (s260-instrumented-rise prior pins (s260-source-configuration))) (en (s260-pin '("core" "rotary_rom" . "CE") pre)) (addr (s260-pin '("core" "rotary_rom" . "AD") pre)))
    (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)) (bitp en) (implies (equal en 1) (and (natp i) (< i 1024) (equal addr (* 16 i)))))
      (equal (s260-observed-lane en :rotary (s260-address-from-pins :rotary (if (natp addr) (logtail 4 addr) :unobserved)) (s260-pin-word (s260-pin '("core" "rotary_rom" . "DO") post) 16 t))
             (s260-reference-rom-row en :rotary i))))
  :hints (("Goal" :cases ((equal (s260-pin '("core" "rotary_rom" . "CE") (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration)))) 1)) :use (stories260k-rtl-rotary-port-returns-the-signed-trained-word-at-every-legal-address
             (:instance s260-all-rom-observer-addresses-select-the-model (bank :rotary) (i i))
             )
           :in-theory (union-theories '(s260-reference-rom-row s260-observed-lane s260-rotary-address-units
                   s260-positive-exp-observer-word bitp natp cons-equal car-cons cdr-cons (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-exp-observed-rom-row
  (b* (((mv & pre post) (s260-instrumented-rise prior pins (s260-source-configuration))) (en (s260-pin '("core" "exponential" . "request_valid_i") pre)) (addr (s260-pin '("core" "exponential" . "index_i") pre)))
    (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)) (bitp en) (implies (equal en 1) (and (equal (s260-pin '("core" "exponential" . "rst_n") pre) 1) (equal (s260-pin '("core" "exponential" . "clear_i") pre) 0) (natp addr) (<= addr 4096))))
      (equal (s260-observed-lane en :exp (s260-address-from-pins :exp addr) (s260-pin-word (s260-pin '("core" "exponential" . "value_o") post) 31 nil))
             (s260-reference-rom-row en :exp addr))))
  :hints (("Goal" :cases ((equal (s260-pin '("core" "exponential" . "request_valid_i") (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration)))) 1)) :use (stories260k-rtl-exponential-port-returns-the-trained-entry-at-every-legal-index
             (:instance s260-all-rom-observer-addresses-select-the-model (bank :exp) (i (s260-pin '("core" "exponential" . "index_i") (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration))))))
             (:instance s260-exp-encoded-at (idx (s260-pin '("core" "exponential" . "index_i") (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration))))) (words (s260-trained-rom-words :exp))) s260-all-model-exp-words-encoded)
           :in-theory (union-theories '(s260-reference-rom-row s260-observed-lane s260-rotary-address-units
                   s260-positive-exp-observer-word bitp natp cons-equal car-cons cdr-cons (:e equal)) (theory 'minimal-theory)))))
(defthm stories260k-rtl-every-observed-rom-read-reports-the-addressed-reference-tensor-value
  (b* (((mv & pre post) (s260-instrumented-rise prior pins (s260-source-configuration)))
       (w (s260-core-pin "weight_read" pre)) (a (s260-core-pin "weight_addr" pre))
       (r (s260-pin '("core" "rotary_rom" . "CE") pre)) (ad (s260-pin '("core" "rotary_rom" . "AD") pre)) (e (s260-pin '("core" "exponential" . "request_valid_i") pre)) (idx (s260-pin '("core" "exponential" . "index_i") pre)))
    (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)) (bitp w) (bitp r) (bitp e)
                  (implies (equal w 1) (and (natp a) (< a 260032)))
                  (implies (equal r 1) (and (natp i) (< i 1024) (equal ad (* 16 i))))
                  (implies (equal e 1) (and (equal (s260-pin '("core" "exponential" . "rst_n") pre) 1) (equal (s260-pin '("core" "exponential" . "clear_i") pre) 0)
                                            (natp idx) (<= idx 4096))))
      (equal (s260-rom-rows pre post)
             (append (s260-reference-rom-row w :weights a) (s260-reference-rom-row r :rotary i)
                     (s260-reference-rom-row e :exp idx)))))
  :hints (("Goal" :use (s260-weights-observed-rom-row s260-rotary-observed-rom-row s260-exp-observed-rom-row)
                  :in-theory (union-theories '(s260-rom-rows) (theory 'minimal-theory))))
  :rule-classes nil)
