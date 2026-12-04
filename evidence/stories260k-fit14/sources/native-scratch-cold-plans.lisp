; Strengthen the 640 certified layer/position checks to a theorem over any
; complete original TP-PLAN. This covers every legal warm-cache starting
; position, every nonempty remaining suffix, all five layers and the head.
(in-package "ACL2")

(include-book "cold-scratch" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s14-cold-lookup-of-sampled-change
 (equal (tp-get index (put-assoc-equal key val data)) (if (equal index key) val (tp-get index data)))
 :hints (("Goal" :induct (put-assoc-equal key val data) :in-theory (enable tp-get)))))

(defthmd s14-exact-definition-after-a-cold-shadow-store
 (equal (s14-word-defined a (s14-mark-word b marks))
   (or (s14-word-defined a marks) (and (equal (s14-cold-group a) (s14-cold-group b))
                                      (equal (s14-cold-bit a) (s14-cold-bit b)))))
 :hints (("Goal" :in-theory (e/d (s14-word-defined s14-mark-word s14-cold-lookup-of-sampled-change
 bitops::logbitp-of-ash-split) (s14-cold-group s14-cold-bit tp-get put-assoc-equal)) :do-not-induct t)))

(defun-sk s14-scratch-marks-include (rich lean)
 (forall address (implies (s14-word-defined address lean) (s14-word-defined address rich))))

(in-theory (disable s14-scratch-marks-include s14-scratch-marks-include-necc))

(local (defthmd s14-cold-subset-after-write
 (implies (s14-scratch-marks-include rich lean) (s14-scratch-marks-include (s14-mark-word key rich) (s14-mark-word key lean)))
 :hints (("Goal" :expand ((s14-scratch-marks-include (s14-mark-word key rich) (s14-mark-word key lean)))
 :use ((:instance s14-scratch-marks-include-necc (address (s14-scratch-marks-include-witness (s14-mark-word key rich) (s14-mark-word key lean)))))
 :in-theory (union-theories '(s14-exact-definition-after-a-cold-shadow-store) (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-cold-subset-ready-args
 (implies (and (s14-scratch-marks-include rich lean) (s14-ready-scratch-args args env lean))
          (s14-ready-scratch-args args env rich))
 :hints (("Goal" :induct (len args) :in-theory (e/d (s14-ready-scratch-args) (s14-word-defined s14-outside-scratch tp-address)))
 ("Subgoal *1/1" :use ((:instance s14-scratch-marks-include-necc (address (tp-address (car args) env))))))))

(defun s14-marks-after-instruction (dec marks)
 (let ((dst (cadar dec))) (if (s14-outside-scratch (car dst)) marks (s14-mark-word (tp-address dst (cadr dec)) marks))))

(defun s14-cold-compare-blocks (n block rich lean)
 (if (zp n) (cons rich lean)
 (let ((dec (tp-decode block (- (tp-count block) n))))
  (s14-cold-compare-blocks (1- n) block (s14-marks-after-instruction dec rich) (s14-marks-after-instruction dec lean)))))

(local (defthmd s14-cold-valid-block-with-additional-definitions
 (let ((a (s14-cold-block n block rich)) (b (s14-cold-block n block lean)))
 (implies (and (s14-scratch-marks-include rich lean) (car b)) (and (car a) (s14-scratch-marks-include (cdr a) (cdr b)))))
 :hints (("Goal" :induct (s14-cold-compare-blocks n block rich lean)
 :expand ((s14-cold-block n block rich) (s14-cold-block n block lean))
 :in-theory (union-theories '(s14-cold-compare-blocks s14-marks-after-instruction s14-cold-subset-after-write s14-cold-subset-ready-args
   car-cons cdr-cons (:e zp) (:e equal)) (theory 'minimal-theory))))))

(defun s14-cold-compare-plans (blocks rich lean)
 (if (endp blocks) (cons rich lean)
   (s14-cold-compare-plans (cdr blocks)
    (cdr (s14-cold-block (tp-count (car blocks)) (car blocks) rich))
    (cdr (s14-cold-block (tp-count (car blocks)) (car blocks) lean)))))

(defthmd s14-any-cold-certified-plan-remains-safe-with-additional-definitions
 (let ((a (s14-cold-plan blocks rich)) (b (s14-cold-plan blocks lean)))
 (implies (and (s14-scratch-marks-include rich lean) (car b)) (and (car a) (s14-scratch-marks-include (cdr a) (cdr b)))))
 :hints (("Goal" :induct (s14-cold-compare-plans blocks rich lean)
 :expand ((s14-cold-plan blocks rich) (s14-cold-plan blocks lean))
 :in-theory (union-theories '(s14-cold-compare-plans s14-cold-valid-block-with-additional-definitions atom endp
   car-cons cdr-cons) (theory 'minimal-theory)))))

(local (defthmd s14-cold-no-undefined-empty-marker
 (not (s14-word-defined address nil))
 :hints (("Goal" :in-theory (enable s14-word-defined tp-get)))))

(local (defthmd s14-any-initial-marks-include-empty
 (s14-scratch-marks-include marks nil)
 :hints (("Goal" :in-theory (union-theories '(s14-scratch-marks-include s14-cold-no-undefined-empty-marker) (theory 'minimal-theory))))))

(local (defthmd s14-richer-marks-have-any-x
 (implies (and (s14-scratch-marks-include rich lean) (s14-x-bank-marked n lean)) (s14-x-bank-marked n rich))
 :hints (("Goal" :induct (s14-x-bank-marked n lean)
 :in-theory (e/d (s14-x-bank-marked) (s14-word-defined)))
 ("Subgoal *1/2" :use ((:instance s14-scratch-marks-include-necc (address (list :x (1- n)))))))))

(local (defthmd s14-scratch-same-mark-key-bit-has-same-definedness
 (implies (and (equal (s14-cold-group a) (s14-cold-group b)) (equal (s14-cold-bit a) (s14-cold-bit b)))
 (equal (s14-word-defined a marks) (s14-word-defined b marks)))
 :hints (("Goal" :in-theory (e/d (s14-word-defined) (s14-cold-group s14-cold-bit tp-get))))))

(local (defthmd s14-x-marked-covers-marker-at-address
 (implies (and (s14-x-bank-marked n rich) (s14-word-defined a (s14-x-markers n))) (s14-word-defined a rich))
 :hints (("Goal" :induct (s14-x-markers n)
  :in-theory (e/d (s14-x-markers s14-x-bank-marked s14-exact-definition-after-a-cold-shadow-store s14-cold-no-undefined-empty-marker)
    (s14-word-defined s14-cold-group s14-cold-bit s14-mark-word)))
 ("Subgoal *1/2" :use ((:instance s14-scratch-same-mark-key-bit-has-same-definedness (b (list :x (1- n))) (marks rich)))))))

(local (defthmd s14-layers-have-their-input-activation-under-any-extra-marks
 (implies (s14-x-bank-marked n rich) (s14-scratch-marks-include rich (s14-x-markers n)))
 :hints (("Goal" :expand ((s14-scratch-marks-include rich (s14-x-markers n)))
 :use ((:instance s14-x-marked-covers-marker-at-address (a (s14-scratch-marks-include-witness rich (s14-x-markers n)))))
 :in-theory (theory 'minimal-theory) :do-not-induct t))))

(local (defthmd s14-cold-plan-append-exact
 (equal (s14-cold-plan (append a b) marks)
   (let ((before (s14-cold-plan a marks))) (and (car before) (s14-cold-plan b (cdr before)))))
 :hints (("Goal" :induct (s14-cold-plan a marks) :in-theory (e/d (s14-cold-plan binary-append) (s14-cold-block tp-count))))))

(local (defthmd s14-cold-one-layer-with-all-prior-definitions
 (implies (and (natp ell) (< ell 5) (natp pos) (< pos 128) (s14-x-bank-marked 64 marks))
   (let ((out (s14-cold-plan (tp-layer ell pos) marks)))
    (and (car out) (s14-x-bank-marked 64 (cdr out)))))
 :hints (("Goal" :use (s14-no-uninitialized-scratch-source-in-any-executable-layer
     (:instance s14-any-cold-certified-plan-remains-safe-with-additional-definitions (blocks (tp-layer ell pos)) (lean (s14-x-markers 64)) (rich marks))
    (:instance s14-richer-marks-have-any-x (n 64) (rich (cdr (s14-cold-plan (tp-layer ell pos) marks)))
                                     (lean (cdr (s14-cold-plan (tp-layer ell pos) (s14-x-markers 64))))))
  :in-theory (union-theories '(s14-check-layer-scratch s14-scratch-layer-covers s14-layers-have-their-input-activation-under-any-extra-marks)
       (theory 'minimal-theory)) :do-not-induct t))))

(defun s14-safe-layer-induction (n pos marks)
 (if (zp n) marks (s14-safe-layer-induction (1- n) pos (cdr (s14-cold-plan (tp-layer (- 5 n) pos) marks)))))

(local (defthmd s14-cold-layer-sequence-has-all-data
 (implies (and (natp n) (<= n 5) (natp pos) (< pos 128) (s14-x-bank-marked 64 marks))
   (let ((out (s14-cold-plan (tp-layers n pos) marks))) (and (car out) (s14-x-bank-marked 64 (cdr out)))))
 :hints (("Goal" :induct (s14-safe-layer-induction n pos marks)
  :in-theory (e/d (s14-safe-layer-induction tp-layers s14-cold-plan-append-exact s14-cold-one-layer-with-all-prior-definitions)
      (s14-cold-plan s14-x-bank-marked tp-layer))
  :expand ((s14-cold-plan nil marks))))))

(defun s14-scratch-position-entry (pos)
 (list (tp-block nil '((:copy (:token) (:tape pos))) 0 pos)
       (tp-block '(64) '((:embed (:x i) (:token) i)) 0 pos)))

(local (defthmd s14-decompose-real-position-into-its-certified-entry-and-five-layers
 (and (equal (tp-position pos) (append (s14-scratch-position-entry pos) (tp-layers 5 pos)))
      (equal (take 2 (tp-position pos)) (s14-scratch-position-entry pos)))
 :hints (("Goal" :in-theory (e/d (tp-position take s14-scratch-position-entry) (tp-block tp-layers))))))

(local (defthmd s14-executable-take-two-of-entry
 (equal (take 2 (append (s14-scratch-position-entry pos) suffix)) (s14-scratch-position-entry pos))
 :hints (("Goal" :in-theory (e/d (s14-scratch-position-entry take binary-append) (tp-block))))))

(local (defthmd s14-cold-position-at-any-legal-index-and-prior-mark-set
 (implies (and (natp pos) (< pos 128))
  (let ((out (s14-cold-plan (tp-position pos) marks)))
   (and (car out) (s14-x-bank-marked 64 (cdr out)))))
 :hints (("Goal" :use ((:instance s14-no-uninitialized-scratch-source-in-any-executable-layer (ell 0))
  (:instance s14-any-cold-certified-plan-remains-safe-with-additional-definitions (blocks (s14-scratch-position-entry pos)) (lean nil) (rich marks))
  (:instance s14-richer-marks-have-any-x (n 64) (rich (cdr (s14-cold-plan (s14-scratch-position-entry pos) marks))) (lean (cdr (s14-cold-plan (s14-scratch-position-entry pos) nil))))
  (:instance s14-cold-layer-sequence-has-all-data (n 5) (marks (cdr (s14-cold-plan (s14-scratch-position-entry pos) marks)))))
 :in-theory (union-theories '(s14-check-position-scratch s14-scratch-entry-covers s14-any-initial-marks-include-empty
   s14-decompose-real-position-into-its-certified-entry-and-five-layers s14-executable-take-two-of-entry s14-cold-plan-append-exact (:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-cold-head-is-ready-after-the-position
 (implies (and (natp pos) (< pos 128) (s14-x-bank-marked 64 marks)) (car (s14-cold-plan (tp-head pos) marks)))
 :hints (("Goal" :use ((:instance s14-no-uninitialized-scratch-source-in-any-executable-layer (ell 0))
    (:instance s14-any-cold-certified-plan-remains-safe-with-additional-definitions (blocks (tp-head pos)) (lean (s14-x-markers 64)) (rich marks)))
 :in-theory (union-theories '(s14-check-position-scratch s14-scratch-head-covers s14-layers-have-their-input-activation-under-any-extra-marks
       (:e natp) (:e <)) (theory 'minimal-theory)) :do-not-induct t))))

(defun s14-cold-safe-position-history (pos remaining marks)
 (if (zp remaining) marks (s14-cold-safe-position-history (1+ pos) (1- remaining) (cdr (s14-cold-plan (tp-position pos) marks)))))

(local (defthmd s14-cold-whole-reference-plan-general
 (implies (and (natp pos) (natp remaining) (<= (+ pos remaining) 128) (< 0 (+ pos remaining))
      (or (posp remaining) (s14-x-bank-marked 64 marks)))
   (car (s14-cold-plan (tp-plan pos remaining) marks)))
 :hints (("Goal" :induct (s14-cold-safe-position-history pos remaining marks)
 :in-theory (e/d (s14-cold-safe-position-history tp-plan s14-cold-plan-append-exact
         s14-cold-head-is-ready-after-the-position s14-cold-position-at-any-legal-index-and-prior-mark-set)
   (tp-position tp-head s14-cold-plan s14-x-bank-marked))))))

(defthmd s14-every-nonempty-original-plan-reads-ordinary-scratch-only-after-it-writes-it
 (implies (and (natp start) (posp count) (<= (+ start count) 128))
     (car (s14-cold-plan (tp-plan start count) nil)))
 :hints (("Goal" :use ((:instance s14-cold-whole-reference-plan-general (pos start) (remaining count) (marks nil)))
 :in-theory (enable natp posp) :do-not-induct t)))
