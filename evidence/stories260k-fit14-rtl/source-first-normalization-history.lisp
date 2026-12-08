(in-package "SV")

(include-book "source-normalization-wires" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defund s260-clear-sum-stage (age regs)
 (and (implies (< 2 age) (equal (nth 3 regs) 0))
      (implies (equal age 8) (equal (nth 0 regs) 0))))
(defthmd s260-clear-sum-follows-the-clock
 (b* (((mv next pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (unsigned-byte-p 3 age) (member-equal pc '(2 59 90)) (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 pc age 0))
     (s260-clear-sum-stage age (s260-rms-registers prior fixed)))
    (s260-clear-sum-stage (1+ age) (s260-rms-registers next fixed))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-normalization-clear-wires s260-zero-copy-on-result-bus
        s260-rms-measured-fields s260-copy-eight-ages)
   :in-theory (union-theories '(s260-clear-sum-stage (:e binary-+) (:e equal) (:e <) (:e 4vec-concat))
                      (theory 'minimal-theory)))))
(defthmd s260-physical-age-in-normalization
 (implies (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 pc age 0))
      (equal (s260-core-pin "age" pre) age))
 :hints (("Goal" :in-theory (enable s260-port-values s260-core-pin s260-pin))))
(defthmd s260-normalization-uses-general-mac
 (b* (((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (unsigned-byte-p 3 age)
      (or (member-equal pc '(3 60 91)) (member-equal pc '(4 61 92))) (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 pc age 0)))
      (s260-product-control pre age 6 0)))
 :hints (("Goal" :do-not '(preprocess) :use (s260-normalization-square-wires s260-normalization-bias-wires
     (:instance s260-physical-age-in-normalization (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
     (:instance s260-live-multiplier-decides-issue-and-store (op 6)))
  :in-theory (union-theories '(s260-product-control (:e member-equal)) (theory 'minimal-theory)))))
(defthmd s260-rms-mac-fits-multiplier
 (and (implies (and (signed-byte-p 48 ss) (signed-byte-p 16 x)) (s260-product-legal 6 0 ss x x))
      (implies (signed-byte-p 47 ss) (s260-product-legal 6 0 10737 ss 256)))
 :hints (("Goal" :in-theory (enable s260-product-legal signed-byte-p integer-range-p))))
(defthmd s260-rms-reference-mac
 (equal (s260-product-exact-value 6 a b c) (+ a (* b c)))
 :hints (("Goal" :use ((:instance s260-model-product-operation (op 6))) :in-theory (union-theories '((:e member-equal) (:e equal) (:e eql) eql) (theory 'minimal-theory)))))
(defthmd s260-rms-zero-extend
  (implies (unsigned-byte-p 48 v) (equal (loghead 48 v) v))
  :hints (("Goal" :in-theory (enable acl2::loghead-identity))))

(defund s260-square-stage (age regs ss x)
 (and (equal (nth 0 regs) (if (equal age 8) (loghead 48 (+ ss (* x x))) (loghead 48 ss)))
      (implies (not (equal age 0))
          (and (equal (nth 1 regs) (loghead 48 ss)) (equal (nth 4 regs) (loghead 16 x))))))
(defthmd s260-square-operands-at-issue
 (b* (((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (member-equal pc '(3 60 91)) (signed-byte-p 48 ss) (signed-byte-p 16 x)
        (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 pc 2 0))
        (s260-square-stage 2 (s260-rms-registers prior fixed) ss x))
     (s260-product-operands pre 6 ss x x)))
 :hints (("Goal" :do-not '(preprocess)
    :use ((:instance s260-normalization-square-wires (age 2)) s260-rms-measured-fields (:instance s260-rms-word-encodings (v ss)))
    :in-theory (union-theories '(s260-square-stage s260-product-operands (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-square-product-and-result
 (b* (((mv next pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (member-equal pc '(3 60 91)) (unsigned-byte-p 3 age) (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 pc age 0))
      (signed-byte-p 48 ss) (signed-byte-p 16 x)
      (s260-square-stage age (s260-rms-registers prior fixed) ss x)
      (s260-product-stage age (s260-product-regs prior fixed) 6 0 ss x x))
    (and (s260-product-stage (1+ age) (s260-product-regs next fixed) 6 0 ss x x)
         (implies (equal age 7) (equal (s260-core-pin "result" pre) (loghead 64 (+ ss (* x x))))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-normalization-uses-general-mac s260-rms-mac-fits-multiplier
       s260-square-operands-at-issue (:instance s260-product-stage-follows-the-source-clock (op 6) (trained 0) (a ss) (b x) (c x)))
   :in-theory (union-theories '(s260-rms-reference-mac) (theory 'minimal-theory)))))
(defthmd s260-square-registers-follow-the-clock
 (b* (((mv next pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (member-equal pc '(3 60 91)) (unsigned-byte-p 3 age) (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 pc age 0))
      (unsigned-byte-p 6 i) (equal (s260-core-pin "ii" pre) i) (equal (s260-x-word i prior) (loghead 16 x))
      (signed-byte-p 48 ss) (signed-byte-p 16 x) (s260-square-stage age (s260-rms-registers prior fixed) ss x)
      (s260-product-stage age (s260-product-regs prior fixed) 6 0 ss x x))
   (s260-square-stage (1+ age) (s260-rms-registers next fixed) ss x)))
 :hints (("Goal" :do-not '(preprocess) :use (s260-copy-eight-ages s260-normalization-square-wires
       (:instance s260-square-input-memory (probe i)) s260-rms-measured-fields s260-square-product-and-result
       (:instance s260-rms-word-encodings (v (+ ss (* x x)))))
   :in-theory (union-theories '(s260-square-stage (:e binary-+) (:e equal)) (theory 'minimal-theory)))))

(defund s260-bias-stage (age regs ss)
 (and (equal (nth 0 regs) (loghead 48 ss))
      (implies (not (equal age 0)) (equal (nth 1 regs) (loghead 48 ss)))
      (implies (equal age 8) (equal (nth 2 regs) (loghead 48 (+ 10737 (* ss 256)))))))
(defthmd s260-bias-operands-at-issue
 (b* (((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (member-equal pc '(4 61 92)) (signed-byte-p 48 ss)
        (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 pc 2 0))
        (s260-bias-stage 2 (s260-rms-registers prior fixed) ss))
     (s260-product-operands pre 6 10737 ss 256)))
 :hints (("Goal" :do-not '(preprocess)
    :use ((:instance s260-normalization-bias-wires (age 2)) s260-rms-measured-fields (:instance s260-rms-word-encodings (v ss)))
    :in-theory (union-theories '(s260-bias-stage s260-product-operands (:e loghead) (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-bias-product-and-result
 (b* (((mv next pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (member-equal pc '(4 61 92)) (unsigned-byte-p 3 age) (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 pc age 0))
      (signed-byte-p 47 ss) (signed-byte-p 48 ss)
      (s260-bias-stage age (s260-rms-registers prior fixed) ss)
      (s260-product-stage age (s260-product-regs prior fixed) 6 0 10737 ss 256))
    (and (s260-product-stage (1+ age) (s260-product-regs next fixed) 6 0 10737 ss 256)
         (implies (equal age 7) (equal (s260-core-pin "result" pre) (loghead 64 (+ 10737 (* ss 256))))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-normalization-uses-general-mac s260-rms-mac-fits-multiplier
       s260-bias-operands-at-issue (:instance s260-product-stage-follows-the-source-clock (op 6) (trained 0) (a 10737) (b ss) (c 256)))
   :in-theory (union-theories '(s260-rms-reference-mac) (theory 'minimal-theory)))))
(defthmd s260-bias-registers-follow-the-clock
 (b* (((mv next pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (member-equal pc '(4 61 92)) (unsigned-byte-p 3 age) (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 pc age 0))
      (signed-byte-p 47 ss) (signed-byte-p 48 ss) (s260-bias-stage age (s260-rms-registers prior fixed) ss)
      (s260-product-stage age (s260-product-regs prior fixed) 6 0 10737 ss 256))
   (s260-bias-stage (1+ age) (s260-rms-registers next fixed) ss)))
 :hints (("Goal" :do-not '(preprocess) :use (s260-copy-eight-ages s260-normalization-bias-wires
       s260-rms-measured-fields s260-bias-product-and-result (:instance s260-rms-word-encodings (v (+ 10737 (* ss 256)))))
   :in-theory (union-theories '(s260-bias-stage (:e binary-+) (:e equal)) (theory 'minimal-theory)))))

(defund s260-embedding-squares (n token)
 (if (zp n) 0
   (let ((x (s260-embedding-coefficient token (1- n))))
     (+ (s260-embedding-squares (1- n) token) (* x x)))))
(defund s260-embedding-in-x-p (n token prior)
 (if (zp n) t
   (and (equal (s260-x-word (1- n) prior) (loghead 16 (s260-embedding-coefficient token (1- n))))
        (s260-embedding-in-x-p (1- n) token prior))))
(defthmd s260-embedding-in-x-at-index
 (implies (and (s260-embedding-in-x-p n token prior) (natp n) (natp i) (< i n))
  (equal (s260-x-word i prior) (loghead 16 (s260-embedding-coefficient token i))))
 :hints (("Goal" :induct (s260-embedding-in-x-p n token prior) :in-theory (enable s260-embedding-in-x-p))))
(defthmd s260-sum-index-and-width
 (implies (and (natp n) (< 0 n) (<= n 64)) (and (natp (1- n)) (unsigned-byte-p 6 (1- n)) (<= (1- n) 64)))
 :hints (("Goal" :in-theory (enable natp unsigned-byte-p integer-range-p))))
(defthmd s260-rms-word-range-at-index
 (implies (and (unsigned-byte-p 9 token) (unsigned-byte-p 6 i))
  (signed-byte-p 10 (s260-embedding-coefficient token i)))
 :hints (("Goal" :use (s260-embedding-rom-word) :in-theory (theory 'minimal-theory))))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(fgl::def-fgl-thm s260-square-one-coefficient-range
 (implies (signed-byte-p 10 x) (and (integerp (* x x)) (<= 0 (* x x)) (<= (* x x) 262144) (signed-byte-p 16 x)))
 :rule-classes nil)
(defthmd s260-first-squares-bound
 (implies (and (unsigned-byte-p 9 token) (natp n) (<= n 64))
    (and (integerp (s260-embedding-squares n token)) (<= 0 (s260-embedding-squares n token))
         (<= (s260-embedding-squares n token) (* 262144 n))))
 :hints (("Goal" :induct (s260-embedding-squares n token) :in-theory (enable s260-embedding-squares))
  ("Subgoal *1/2" :use (s260-sum-index-and-width (:instance s260-rms-word-range-at-index (i (1- n)))
      (:instance s260-square-one-coefficient-range (x (s260-embedding-coefficient token (1- n))))) :expand ((s260-embedding-squares n token)))))
(defthmd s260-first-normalization-widths
 (implies (and (unsigned-byte-p 9 token) (natp n) (<= n 64))
   (let ((ss (s260-embedding-squares n token)))
      (and (signed-byte-p 47 ss) (signed-byte-p 48 ss) (unsigned-byte-p 48 ss)
           (unsigned-byte-p 48 (+ 10737 (* ss 256))) (< 0 (+ 10737 (* ss 256)))))) 
 :hints (("Goal" :use (s260-first-squares-bound) :in-theory (enable unsigned-byte-p signed-byte-p integer-range-p))))
(defthmd s260-each-normalization-clock-preserves-an-x-word
 (b* (((mv next pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (unsigned-byte-p 6 probe) (unsigned-byte-p 3 age) (unsigned-byte-p 6 i) (equal (s260-core-pin "ii" pre) i)
        (or (member-equal pc '(2 59 90)) (member-equal pc '(3 60 91)) (member-equal pc '(4 61 92))) (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 pc age 0)))
       (equal (s260-x-word probe next) (s260-x-word probe prior))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-square-input-memory s260-x-memory-without-write
       s260-normalization-clear-wires s260-normalization-bias-wires)
     :in-theory (union-theories '((:e equal) (:e bitp)) (theory 'minimal-theory)))))
(defthmd s260-no-embedding-words (s260-embedding-in-x-p 0 token prior) :hints (("Goal" :expand ((s260-embedding-in-x-p 0 token prior)))))
(defthmd s260-normalization-preserves-the-vector
 (b* (((mv next pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (natp n) (<= n 64) (bitp rx) (unsigned-byte-p 3 age) (unsigned-byte-p 6 i) (equal (s260-core-pin "ii" pre) i)
        (or (member-equal pc '(2 59 90)) (member-equal pc '(3 60 91)) (member-equal pc '(4 61 92))) (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 pc age 0))
        (s260-embedding-in-x-p n token prior))
       (s260-embedding-in-x-p n token next)))
 :hints (("Goal" :induct (s260-embedding-squares n token) :expand ((:free (pr) (s260-embedding-in-x-p n token pr))) :in-theory (union-theories '(s260-no-embedding-words (:induction s260-embedding-squares) zp natp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :do-not '(preprocess) :use (s260-sum-index-and-width (:instance s260-each-normalization-clock-preserves-an-x-word (probe (1- n))))
    :expand ((:free (pr) (s260-embedding-in-x-p n token pr))) :in-theory (union-theories '(zp natp) (theory 'minimal-theory)))))

(defund s260-first-rms-pc (tick)
  (cond ((< tick 528) 2) ((< tick 1040) 3) ((< tick 1048) 4) (t 5)))
(defund s260-first-rms-index (tick)
  (if (eql (s260-first-rms-pc tick) 3) (- (ash (nfix tick) -3) 66) 0))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(fgl::def-fgl-thm s260-first-rms-clock-coordinates
 (implies (and (unsigned-byte-p 11 tick) (<= 520 tick) (< tick 1048))
   (b* ((pc (s260-first-rms-pc tick)) (i (s260-first-rms-index tick)) (age (loghead 3 tick))
        (next-pc (s260-first-rms-pc (1+ tick))) (next-i (s260-first-rms-index (1+ tick))))
     (and (or (equal pc 2) (equal pc 3) (equal pc 4)) (unsigned-byte-p 6 i) (unsigned-byte-p 3 age)
       (equal (s260-opening-cursor tick limit) (list 1 0 pc age i 0 0 0 0 limit))
       (equal (loghead 3 (1+ tick)) (if (equal age 7) 0 (1+ age)))
       (equal next-pc (if (and (equal age 7) (or (not (equal pc 3)) (equal i 63))) (1+ pc) pc))
       (equal next-i (if (equal next-pc 3)
                   (if (equal pc 2) 0 (if (equal age 7) (1+ i) i)) 0))
       (implies (not (equal pc 3)) (equal i 0)))))
 :rule-classes nil)
(defthmd s260-first-rms-cursor-layout
 (implies (and (unsigned-byte-p 11 tick) (<= 520 tick) (< tick 1048))
   (equal (s260-opening-cursor tick limit)
       (list 1 0 (s260-first-rms-pc tick) (loghead 3 tick) (s260-first-rms-index tick) 0 0 0 0 limit)))
 :hints (("Goal" :use (s260-first-rms-clock-coordinates) :in-theory (theory 'minimal-theory))))
(defthmd s260-normalization-controls-from-cursor
 (b* (((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (unsigned-byte-p 11 tick) (<= 520 tick) (< tick 1048)
      (equal (s260-saved-cursor prior fixed) (s260-opening-cursor tick limit)) (equal (s260-pin "clear" pre) 0))
    (and (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 (s260-first-rms-pc tick) (loghead 3 tick) 0))
         (equal (s260-core-pin "ii" pre) (s260-first-rms-index tick)))))
 :hints (("Goal" :use (s260-embedding-input-indices)
     :in-theory (union-theories '(s260-first-rms-cursor-layout s260-run-nth-cons (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-embedding-sum-after-one-more-coordinate
 (implies (natp i) (equal (s260-embedding-squares (1+ i) token)
    (+ (s260-embedding-squares i token) (* (s260-embedding-coefficient token i) (s260-embedding-coefficient token i)))))
 :hints (("Goal" :expand ((s260-embedding-squares (1+ i) token)))))
(defthmd s260-sum-at-zero (equal (s260-embedding-squares 0 token) 0)
 :hints (("Goal" :expand ((s260-embedding-squares 0 token)))))

(defund s260-first-rms-data (pc age i token rr mr)
 (case pc
   (2 (s260-clear-sum-stage age rr))
   (3 (let ((ss (s260-embedding-squares i token)) (x (s260-embedding-coefficient token i)))
          (and (s260-square-stage age rr ss x) (s260-product-stage age mr 6 0 ss x x))))
   (4 (let ((ss (s260-embedding-squares 64 token)))
          (and (s260-bias-stage age rr ss) (s260-product-stage age mr 6 0 10737 ss 256))))
   (otherwise (s260-bias-stage 8 rr (s260-embedding-squares 64 token)))))
(defthmd s260-rms-square-index-in-vector
 (implies (unsigned-byte-p 6 i) (and (natp i) (< i 64) (<= i 64)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp))))
(defthmd s260-first-rms-data-follows-physical-edge
 (b* (((mv next pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (unsigned-byte-p 9 token) (unsigned-byte-p 6 i) (unsigned-byte-p 3 age)
         (or (equal pc 2) (equal pc 3) (equal pc 4)) (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 pc age 0)) (equal (s260-core-pin "ii" pre) i)
         (s260-embedding-in-x-p 64 token prior)
         (s260-first-rms-data pc age i token (s260-rms-registers prior fixed) (s260-product-regs prior fixed)))
     (and (s260-first-rms-data pc (1+ age) i token (s260-rms-registers next fixed) (s260-product-regs next fixed))
          (s260-embedding-in-x-p 64 token next))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-rms-square-index-in-vector
    (:instance s260-normalization-preserves-the-vector (n 64)) (:instance s260-embedding-in-x-at-index (n 64))
    (:instance s260-first-normalization-widths (n i)) (:instance s260-first-normalization-widths (n 64)) s260-rms-word-range-at-index
    (:instance s260-square-one-coefficient-range (x (s260-embedding-coefficient token i)))
    s260-clear-sum-follows-the-clock (:instance s260-square-registers-follow-the-clock (ss (s260-embedding-squares i token)) (x (s260-embedding-coefficient token i)))
    (:instance s260-square-product-and-result (ss (s260-embedding-squares i token)) (x (s260-embedding-coefficient token i)))
    (:instance s260-bias-registers-follow-the-clock (ss (s260-embedding-squares 64 token))) (:instance s260-bias-product-and-result (ss (s260-embedding-squares 64 token))))
   :in-theory (union-theories '(s260-first-rms-data (:e natp) (:e <) (:e member-equal) eql (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-rms-at-slot-boundary
 (implies (and (s260-first-rms-data pc 8 i token rr mr) (natp i) (or (equal pc 2) (equal pc 3) (equal pc 4)))
   (s260-first-rms-data (if (and (equal pc 3) (not (equal i 63))) 3 (1+ pc)) 0
     (if (and (equal pc 3) (not (equal i 63))) (1+ i) 0) token rr mr))
 :hints (("Goal" :do-not '(preprocess) :cases ((equal i 63))
    :use (s260-embedding-sum-after-one-more-coordinate (:instance s260-embedding-sum-after-one-more-coordinate (i 63)))
    :in-theory (union-theories '(s260-first-rms-data s260-product-stage-before-issue-and-after-store s260-clear-sum-stage
      s260-square-stage s260-bias-stage s260-sum-at-zero (:e natp) (:e <) (:e loghead) (:e binary-+) (:e equal) eql) (theory 'minimal-theory)))))
(defund s260-first-rms-prefix (tick limit token prior fixed)
 (and (equal (s260-saved-cursor prior fixed) (s260-opening-cursor tick limit))
      (s260-embedding-in-x-p 64 token prior)
      (s260-first-rms-data (s260-first-rms-pc tick) (loghead 3 tick) (s260-first-rms-index tick) token
           (s260-rms-registers prior fixed) (s260-product-regs prior fixed))))
(defthmd s260-first-rms-prefix-advances
 (b* (((mv next pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (unsigned-byte-p 11 tick) (<= 520 tick) (< tick 1048) (unsigned-byte-p 7 limit)
      (unsigned-byte-p 9 token) (s260-first-rms-prefix tick limit token prior fixed) (equal (s260-pin "clear" pre) 0))
    (s260-first-rms-prefix (1+ tick) limit token next fixed)))
 :hints (("Goal" :do-not '(preprocess) :cases ((equal (loghead 3 tick) 7))
    :use (s260-first-rms-clock-coordinates s260-normalization-controls-from-cursor s260-one-opening-clock-from-the-source
       (:instance s260-rms-square-index-in-vector (i (s260-first-rms-index tick)))
       (:instance s260-first-rms-data-follows-physical-edge (pc (s260-first-rms-pc tick)) (age (loghead 3 tick)) (i (s260-first-rms-index tick)))
       (:instance s260-rms-at-slot-boundary (pc (s260-first-rms-pc tick)) (i (s260-first-rms-index tick))
         (rr (s260-rms-registers (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) fixed)) fixed))
         (mr (s260-product-regs (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) fixed)) fixed))))
   :in-theory (union-theories '(s260-first-rms-prefix s260-same-service-state s260-same-command-contact (:e s260-original-name-p)
      (:e equal) (:e binary-+) eql) (theory 'minimal-theory)))))

(defthmd s260-rms-step-on-input
 (b* ((fixed (s260-source-configuration)) ((mv next pre &) (s260-service-rise prior p fixed)))
  (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p)) (unsigned-byte-p 11 tick) (<= 520 tick) (< tick 1048)
       (unsigned-byte-p 7 limit) (unsigned-byte-p 9 token)
       (s260-first-rms-prefix tick limit token prior fixed) (equal (s260-pin "clear" pre) 0))
     (s260-first-rms-prefix (1+ tick) limit token next fixed)))
 :hints (("Goal" :use (s260-binary-pin-is-a-pair (:instance s260-first-rms-prefix-advances (rx (cadr p)) (fixed (s260-source-configuration))))
   :in-theory (union-theories '(s260-same-service-state s260-same-command-contact (:e s260-original-name-p) (:e bitp)) (theory 'minimal-theory)))))
(defthmd s260-rms-count-bounds
 (implies (and (natp tick) (<= 520 tick) (natp k) (<= (+ tick (1+ k)) 1048))
   (and (natp (1+ tick)) (<= 520 (1+ tick)) (unsigned-byte-p 11 tick) (< tick 1048)
        (equal (+ (1+ tick) k) (+ tick (1+ k)))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp))))
(defthmd s260-complete-rms-prefix
 (b* ((fixed (s260-source-configuration)) (after (s260-state-after-pins pins prior fixed)))
  (implies (and (acl2::tp-pins-p pins) (s260-released-before-clear-p pins prior fixed)
        (natp tick) (<= 520 tick) (<= (+ tick (len pins)) 1048) (unsigned-byte-p 7 limit) (unsigned-byte-p 9 token)
        (s260-first-rms-prefix tick limit token prior fixed))
    (s260-first-rms-prefix (+ tick (len pins)) limit token after fixed)))
 :hints (("Goal" :induct (s260-opening-induct pins prior (s260-source-configuration) tick)
     :in-theory (union-theories '(s260-opening-induct s260-state-after-pins s260-released-before-clear-p acl2::tp-pins-p s260-same-service-state len endp atom) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance s260-rms-step-on-input (p (car pins))) (:instance s260-rms-count-bounds (k (len (cdr pins)))))
     :expand ((acl2::tp-pins-p pins) (s260-released-before-clear-p pins prior (s260-source-configuration)) (len pins) (s260-state-after-pins pins prior (s260-source-configuration)))
     :in-theory (union-theories '(s260-same-service-state nfix natp (:type-prescription len) endp atom car-cons cdr-cons) (theory 'minimal-theory)))
   ("Subgoal *1/1" :expand ((len pins) (s260-state-after-pins pins prior (s260-source-configuration)))
     :in-theory (union-theories '(endp atom natp unicity-of-0 commutativity-of-+ fix) (theory 'minimal-theory)))))

(defthmd s260-first-embedding-physical-word-at-520
 (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1) (bitp rx) (bitp fetch-rx) (acl2::tp-pins-p seven) (s260-released-inputs-p seven) (equal (len seven) 7) (acl2::tp-pins-p pins) (s260-released-inputs-p pins) (equal (len pins) 512) (unsigned-byte-p 6 probe))
    (equal (s260-x-word probe (s260-state-after-pins pins (s260-state-after-pins (cons (list 1 fetch-rx) seven) (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))) (loghead 16 (s260-embedding-coefficient (car (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) probe))))
 :hints (("Goal" :do-not '(preprocess) :use (stories260k-rtl-the-first-step-stores-each-completed-embedding-coordinate-in-physical-scratch-memory s260-last-embedding-store-bound)
   :in-theory (union-theories '(s260-embedding-coefficient (:e <)) (theory 'minimal-theory)))))
(defthmd s260-first-embedding-vector-at-520
 (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1) (bitp rx) (bitp fetch-rx) (acl2::tp-pins-p seven) (s260-released-inputs-p seven) (equal (len seven) 7) (acl2::tp-pins-p pins) (s260-released-inputs-p pins) (equal (len pins) 512) (natp n) (<= n 64)) (s260-embedding-in-x-p n (car (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) (s260-state-after-pins pins (s260-state-after-pins (cons (list 1 fetch-rx) seven) (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))))
 :hints (("Goal" :induct (s260-embedding-squares n token) :expand ((:free (pr tkn) (s260-embedding-in-x-p n tkn pr)))
       :in-theory (union-theories '(s260-no-embedding-words (:induction s260-embedding-squares) zp natp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :do-not '(preprocess) :use (s260-sum-index-and-width (:instance s260-first-embedding-physical-word-at-520 (probe (1- n))))
      :expand ((:free (pr tkn) (s260-embedding-in-x-p n tkn pr))) :in-theory (union-theories '(zp natp) (theory 'minimal-theory)))))
(defthmd s260-before-clearing-first-sum
 (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1) (bitp rx) (bitp fetch-rx) (acl2::tp-pins-p seven) (s260-released-inputs-p seven) (equal (len seven) 7) (acl2::tp-pins-p pins) (s260-released-inputs-p pins) (equal (len pins) 512)) (s260-first-rms-prefix 520 (1- (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (car (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) (s260-state-after-pins pins (s260-state-after-pins (cons (list 1 fetch-rx) seven) (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration)) (s260-source-configuration)))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-first-embedding-vector-at-520 (n 64)) (:instance s260-reachable-embedding-window (probe 0)))
  :in-theory (union-theories '(s260-first-rms-prefix s260-first-rms-data s260-clear-sum-stage s260-embedding-prefix
    (:e s260-first-rms-pc) (:e s260-first-rms-index) (:e loghead) (:e unsigned-byte-p) (:e natp) (:e <) (:e equal) eql (:e binary-+)) (theory 'minimal-theory)))))
(defthmd s260-length-of-rms-window
 (implies (and (bitp fetch-rx) (acl2::tp-pins-p seven) (s260-released-inputs-p seven) (equal (len seven) 7) (acl2::tp-pins-p pins) (s260-released-inputs-p pins) (equal (len pins) 512) (acl2::tp-pins-p more) (s260-released-inputs-p more) (<= (len more) 528))
   (and (acl2::tp-pins-p (append (cons (list 1 fetch-rx) seven) (append pins more))) (s260-released-inputs-p (append (cons (list 1 fetch-rx) seven) (append pins more))) (<= (len (append (cons (list 1 fetch-rx) seven) (append pins more))) 1872) (<= (+ 520 (len more)) 1048)))
 :hints (("Goal" :use ((:instance s260-valid-first-clock-plus-tail (tail seven))
       (:instance s260-released-inputs-and-bits-append (a pins) (b more))
       (:instance s260-released-inputs-and-bits-append (a (cons (list 1 fetch-rx) seven)) (b (append pins more))))
   :in-theory (union-theories '(acl2::len-of-append (:type-prescription len)) (theory 'minimal-theory)))))
(defthmd s260-physical-rms-window-before-next-byte
 (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1) (bitp rx) (bitp fetch-rx) (acl2::tp-pins-p seven) (s260-released-inputs-p seven) (equal (len seven) 7) (acl2::tp-pins-p pins) (s260-released-inputs-p pins) (equal (len pins) 512) (acl2::tp-pins-p more) (s260-released-inputs-p more) (<= (len more) 528)) (s260-released-before-clear-p more (s260-state-after-pins pins (s260-state-after-pins (cons (list 1 fetch-rx) seven) (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration)) (s260-source-configuration)))
 :hints (("Goal" :do-not '(preprocess) :use (s260-length-of-rms-window s260-receiver-lead-after-first-launch
     (:instance s260-enough-time-before-next-byte (pins (append (cons (list 1 fetch-rx) seven) (append pins more))) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration)))
     (:instance s260-no-clear-append-suffix (a (cons (list 1 fetch-rx) seven)) (b (append pins more)) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration)))
     (:instance s260-no-clear-append-suffix (a pins) (b more) (prior (s260-state-after-pins (cons (list 1 fetch-rx) seven) (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration))))
   :in-theory (theory 'minimal-theory))))

(defthmd s260-reachable-first-rms-prefix
 (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1) (bitp rx) (bitp fetch-rx) (acl2::tp-pins-p seven) (s260-released-inputs-p seven) (equal (len seven) 7) (acl2::tp-pins-p pins) (s260-released-inputs-p pins) (equal (len pins) 512) (acl2::tp-pins-p more) (s260-released-inputs-p more) (<= (len more) 528))
   (s260-first-rms-prefix (+ 520 (len more)) (1- (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (car (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) (s260-state-after-pins more (s260-state-after-pins pins (s260-state-after-pins (cons (list 1 fetch-rx) seven) (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration)) (s260-source-configuration)) (s260-source-configuration)))
 :hints (("Goal" :do-not '(preprocess) :use (s260-before-clearing-first-sum s260-length-of-rms-window
          s260-physical-rms-window-before-next-byte s260-first-command-token-fits
          (:instance s260-complete-rms-prefix (pins more) (prior (s260-state-after-pins pins (s260-state-after-pins (cons (list 1 fetch-rx) seven) (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))) (tick 520) (token (car (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (limit (1- (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))))))
      :in-theory (union-theories '((:e natp) (:e <)) (theory 'minimal-theory)))))
(defthmd s260-at-square-root-entry
  (implies (and (unsigned-byte-p 9 token) (s260-first-rms-prefix 1048 limit token prior fixed))
    (let ((ss (s260-embedding-squares 64 token)) (registers (s260-rms-registers prior fixed)))
       (and (equal (nth 0 registers) ss) (equal (nth 2 registers) (+ 10737 (* ss 256)))
            (< 0 (nth 2 registers)) (unsigned-byte-p 48 (nth 2 registers)))))
 :hints (("Goal" :use ((:instance s260-first-normalization-widths (n 64)))
    :in-theory (union-theories '(s260-first-rms-prefix s260-first-rms-data s260-bias-stage s260-rms-zero-extend
        (:e s260-first-rms-pc) (:e s260-first-rms-index) (:e natp) (:e <) (:e equal) eql) (theory 'minimal-theory)))))
(defthm stories260k-rtl-first-step-reaches-square-root-with-the-exact-trained-embedding-sum-and-denominator
 (b* ((fixed (s260-source-configuration)) (reference (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
      (token (car (acl2::tp-get :tape reference)))
      (before-step (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
      ((mv launched & &) (s260-instrumented-rise before-step (list 1 rx) fixed))
      (after-copy (s260-state-after-pins (cons (list 1 fetch-rx) seven) launched fixed))
      (after-embedding (s260-state-after-pins pins after-copy fixed))
      (state-at-root (s260-state-after-pins more after-embedding fixed))
      (registers (s260-rms-registers state-at-root fixed)) (ss (s260-embedding-squares 64 token)))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
          (eql (nth 1 (s260-nonrunning-actions reference)) 1) (bitp rx) (bitp fetch-rx)
          (acl2::tp-pins-p seven) (s260-released-inputs-p seven) (equal (len seven) 7)
          (acl2::tp-pins-p pins) (s260-released-inputs-p pins) (equal (len pins) 512)
          (acl2::tp-pins-p more) (s260-released-inputs-p more) (equal (len more) 528))
      (and (equal (s260-saved-cursor state-at-root fixed) (s260-opening-cursor 1048 (1- (len (acl2::tp-get :tape reference)))))
           (equal (nth 0 registers) ss) (equal (nth 2 registers) (+ 10737 (* ss 256)))
           (< 0 (nth 2 registers)) (unsigned-byte-p 48 (nth 2 registers)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-reachable-first-rms-prefix s260-first-command-token-fits
           (:instance s260-at-square-root-entry (limit (1- (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset)))))) (token (car (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (prior (s260-state-after-pins more (s260-state-after-pins pins (s260-state-after-pins (cons (list 1 fetch-rx) seven) (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration)) (s260-source-configuration))) (fixed (s260-source-configuration))))
    :in-theory (union-theories '(s260-first-rms-prefix (:e binary-+) (:e <)) (theory 'minimal-theory)))) :rule-classes nil)
