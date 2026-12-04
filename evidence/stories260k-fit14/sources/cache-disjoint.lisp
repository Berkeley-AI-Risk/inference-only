(in-package "ACL2")
(include-book "cache-footprint" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/sets" :dir :system))
(local (in-theory (disable tp-run-plan tp-run-block tp-transaction tp-decode tp-count tp-value tp-read
                           tp-args tp-write tp-address tp-index tp-get tp-plan
                           tp-layers tp-position tp-head m5d-plan-split (tau-system)
                           m5d-key m5d-lookup m5d-agree m5d-agree-necc
                           m5d-head-only-write m5d-same-write-kills-difference)))
(defun m5d-key-bank (key)
  (if (consp (car key)) (caar key) (cdr key)))
(local (defthm m5d-zero-length (iff (equal (len xs) 0) (atom xs)) :hints (("Goal" :expand ((len xs))))))
(local (defthm m5d-first-butlast
  (implies (consp xs) (equal (car (butlast (cons bank xs) 1)) bank))
  :hints (("Goal" :in-theory (enable butlast)))))
(local (defthm m5d-butlast-consp
  (implies (consp xs) (consp (butlast (cons bank xs) 1)))
  :hints (("Goal" :in-theory (enable butlast)))))
(local (defthm m5d-bank-cons
  (implies (true-listp xs) (equal (m5d-key-bank (m5d-key (cons bank xs))) bank))
  :hints (("Goal" :cases ((consp xs)) :in-theory (enable m5d-key)))))
(local (defthm m5d-bank-of-template
  (equal (m5d-key-bank (m5d-key (tp-address raw env))) (car raw))
  :hints (("Goal" :in-theory (enable tp-address)))))
(defun m5d-banksetp (dirty banks)
 (if (atom dirty) t
   (and (member-equal (m5d-key-bank (car dirty)) banks)
        (m5d-banksetp (cdr dirty) banks))))
(local (defthm m5d-member-bank
  (implies (and (m5d-banksetp dirty banks) (member-equal key dirty))
           (member-equal (m5d-key-bank key) banks))))
(local (defthm m5d-address-outside-banks
  (implies (and (m5d-banksetp dirty banks) (not (member-equal (car spec) banks)))
           (not (member-equal (m5d-key (tp-address spec env)) dirty)))
  :hints (("Goal" :use ((:instance m5d-member-bank (key (m5d-key (tp-address spec env)))))
                  :in-theory (disable m5d-member-bank m5d-key-bank m5d-banksetp member-equal)))))
(defun m5d-outside-args (args banks)
 (if (atom args) t
   (and (or (not (consp (car args))) (not (member-equal (caar args) banks)))
        (m5d-outside-args (cdr args) banks))))
(defun m5d-outside-body (body banks)
  (if (atom body) t
    (and (not (member-equal (car (cadar body)) banks))
         (m5d-outside-args (cddar body) banks)
         (m5d-outside-body (cdr body) banks))))
(defun m5d-outside-plan (plan banks)
 (if (atom plan) t
   (and (m5d-outside-body (cadar plan) banks) (m5d-outside-plan (cdr plan) banks))))
(local (defthm m5d-outside-args-clean
  (implies (and (m5d-banksetp dirty banks) (m5d-outside-args args banks))
           (m5d-clean-inputs args env dirty))
  :hints (("Goal" :induct (m5d-outside-args args banks)
                  :in-theory (disable m5d-key-bank m5d-banksetp member-equal)))))
(local (defthm m5d-outside-nth
  (implies (and (not (member-equal nil banks)) (m5d-outside-body body banks))
           (and (not (member-equal (car (cadr (nth n body))) banks))
                (m5d-outside-args (cddr (nth n body)) banks)))
  :hints (("Goal" :induct (nth n body)))))
(local (defthm m5d-outside-shape
 (implies (and (not (member-equal nil banks)) (m5d-outside-body (cadr blk) banks))
          (and (not (member-equal (car (cadar (tp-decode blk n))) banks))
               (m5d-outside-args (cddar (tp-decode blk n)) banks)))
 :hints (("Goal" :use ((:instance m5d-outside-nth (body (cadr blk)) (n (mod (nfix n) (max 1 (len (cadr blk)))))))
          :in-theory (union-theories '(tp-decode car-cons cdr-cons) (theory 'minimal-theory))))))
(local (defthm m5d-outside-decoded
 (implies (and (m5d-banksetp dirty banks) (not (member-equal nil banks)) (m5d-outside-body (cadr blk) banks))
          (and (not (member-equal (m5d-dest-key (tp-decode blk n)) dirty))
               (m5d-clean-inputs (cddar (tp-decode blk n)) (cadr (tp-decode blk n)) dirty)))
 :hints (("Goal" :use (m5d-outside-shape
                        (:instance m5d-outside-args-clean (args (cddar (tp-decode blk n))) (env (cadr (tp-decode blk n))))
                        (:instance m5d-address-outside-banks (spec (cadar (tp-decode blk n))) (env (cadr (tp-decode blk n)))))
          :in-theory (union-theories '(m5d-dest-key) (theory 'minimal-theory))))))
(local (defthm m5d-remove-missing
  (implies (and (true-listp xs) (not (member-equal x xs))) (equal (remove-equal x xs) xs))))
(local (defun m5d-count-down (n) (if (zp n) nil (m5d-count-down (1- n)))))
(local (defthm m5d-outside-block-preserves
  (implies (and (true-listp dirty) (m5d-banksetp dirty banks) (not (member-equal nil banks)) (m5d-outside-body (cadr blk) banks))
          (equal (m5d-block-transfer n blk dirty) (cons t dirty)))
  :hints (("Goal" :induct (m5d-count-down n)
    :expand ((m5d-block-transfer n blk dirty))
    :in-theory (disable m5d-key-bank m5d-banksetp m5d-outside-body m5d-dest-key member-equal remove-equal m5d-clean-inputs)))))
(defthm m5d-outside-plan-preserves
  (implies (and (true-listp dirty) (m5d-banksetp dirty banks) (not (member-equal nil banks)) (m5d-outside-plan plan banks))
          (equal (m5d-plan-transfer plan dirty) (cons t dirty)))
  :hints (("Goal" :induct (m5d-outside-plan plan banks)
           :in-theory (disable m5d-block-transfer m5d-banksetp member-equal m5d-outside-body)))
  :rule-classes nil)
(defthm m5d-outside-plan-append
 (equal (m5d-outside-plan (append a b) banks)
        (and (m5d-outside-plan a banks) (m5d-outside-plan b banks))))
(defthm m5d-agreement-monotone
  (implies (and (subsetp-equal dirty larger) (m5d-agree dirty a b)) (m5d-agree larger a b))
  :hints (("Goal" :expand ((m5d-agree larger a b)) :use ((:instance m5d-agree-necc (key (m5d-agree-witness larger a b))))
                  :in-theory (disable m5d-lookup)))
  :rule-classes nil)
