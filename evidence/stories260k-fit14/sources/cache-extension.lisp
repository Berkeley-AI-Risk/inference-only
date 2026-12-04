(in-package "ACL2")
(include-book "cache-disjoint" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "std/lists/append" :dir :system))
(local (in-theory (disable tp-run-plan tp-run-block tp-transaction tp-decode tp-count tp-value tp-read
                           tp-args tp-write tp-address tp-index tp-get tp-plan tp-layers tp-layer
                           tp-rms tp-project tp-rope tp-attend tp-block tp-position tp-head m5d-plan-split (tau-system)
                           m5d-key m5d-lookup m5d-agree m5d-agree-necc
                           (:definition m5d-block-transfer) (:definition m5d-block-only-writes)
                           (:definition m5d-plan-transfer) (:definition m5d-plan-only-writes))))
(defun m5d-vector-keys (name n)
  (if (zp n) nil (cons (m5d-key (list name (1- n))) (m5d-vector-keys name (1- n)))))
(defconst *m5d-private-banks* '(:logit :best :winner))
(defconst *m5d-private* (append (list (m5d-key '(:best)) (m5d-key '(:winner))) (m5d-vector-keys :logit 512)))
(defconst *m5d-head-writes*
  (append (list (m5d-key '(:ss)) (m5d-key '(:den)) (m5d-key '(:a))) (m5d-vector-keys :n 64) *m5d-private*))

; Cut immediately after the first layer's first RMS, which has initialized
; every previous head location that the remaining transformer can read.
(defun m5d-entry (pos) (take 6 (tp-position pos)))
(defun m5d-remainder (pos) (nthcdr 6 (tp-position pos)))
(local (defthm m5d-position-parts
 (equal (append (m5d-entry pos) (m5d-remainder pos)) (tp-position pos))
 :hints (("Goal" :in-theory (enable tp-position tp-layers tp-layer tp-rms tp-block)))))
(local (defthm m5d-head-canonical
 (and (m5d-canonicalizable (tp-head pos))
      (equal (m5d-canonical-plan (tp-head pos)) (tp-head 0)))
 :hints (("Goal" :in-theory (enable tp-head tp-rms tp-block)))))
(local (defthm m5d-entry-canonical
 (and (m5d-canonicalizable (m5d-entry pos))
      (equal (m5d-canonical-plan (m5d-entry pos)) (m5d-entry 0)))
 :hints (("Goal" :in-theory (enable tp-position tp-layers tp-layer tp-rms tp-block)))))
(local (defthm m5d-layer-excludes-private
 (m5d-outside-plan (tp-layer ell pos) *m5d-private-banks*)
 :hints (("Goal" :in-theory (enable tp-layer tp-rms tp-project tp-rope tp-attend tp-block)))))
(local (defthm m5d-layers-exclude-private
 (m5d-outside-plan (tp-layers n pos) *m5d-private-banks*)
 :hints (("Goal" :induct (tp-layers n pos) :in-theory (enable tp-layers)))))
(local (defthm m5d-position-excludes-private
 (m5d-outside-plan (tp-position pos) *m5d-private-banks*)
 :hints (("Goal" :in-theory (enable tp-position tp-block)))))
(local (defthm m5d-outside-tail
 (implies (m5d-outside-plan plan banks) (m5d-outside-plan (nthcdr n plan) banks))
 :hints (("Goal" :induct (nthcdr n plan)))))

(local (defthm m5d-head-transfer-at-zero
 (equal (m5d-plan-transfer (tp-head 0) *m5d-head-writes*) '(t))
 :hints (("Goal" :in-theory (enable (:e tp-head))))))
(local (defthm m5d-all-head-writes-at-zero
 (m5d-plan-only-writes (tp-head 0) *m5d-head-writes*)
 :hints (("Goal" :in-theory (enable (:e tp-head))))))
(local (defthm m5d-entry-transfer-at-zero
 (equal (m5d-plan-transfer (m5d-entry 0) *m5d-head-writes*) (cons t *m5d-private*))
 :hints (("Goal" :in-theory (enable (:e m5d-entry) (:e tp-position))))))
(local (in-theory (disable m5d-entry m5d-remainder m5d-plan-transfer m5d-plan-only-writes
                           m5d-canonical-plan m5d-canonicalizable m5d-outside-plan)))
(defthm m5d-old-head-preserves-nonhead-cells
  (m5d-agree *m5d-head-writes* (tp-run-plan (tp-head pos) ram rom tape) ram)
  :hints (("Goal" :use ((:instance m5d-canonical-writes (plan (tp-head pos)) (dirty *m5d-head-writes*))
                         (:instance m5d-checked-writes (plan (tp-head pos)) (dirty *m5d-head-writes*) (a ram) (b ram))))))
(local (defthm m5d-entry-erases-rms-scratch
  (implies (m5d-agree *m5d-head-writes* a b)
           (m5d-agree *m5d-private*
              (tp-run-plan (m5d-entry pos) a rom tape) (tp-run-plan (m5d-entry pos) b rom tape)))
  :hints (("Goal" :use ((:instance m5d-canonical-transfer (plan (m5d-entry pos)) (dirty *m5d-head-writes*))
                         (:instance m5d-checked-plan-transfer (plan (m5d-entry pos)) (dirty *m5d-head-writes*)))))))
(local (defthm m5d-remainder-excludes-head-scratch
 (m5d-outside-plan (m5d-remainder pos) *m5d-private-banks*)
 :hints (("Goal" :use ((:instance m5d-outside-tail (n 6) (plan (tp-position pos)) (banks *m5d-private-banks*)))
                 :in-theory (enable m5d-remainder)))))
(local (defthm m5d-remainder-preserves-private
 (implies (m5d-agree *m5d-private* a b)
          (m5d-agree *m5d-private*
            (tp-run-plan (m5d-remainder pos) a rom tape) (tp-run-plan (m5d-remainder pos) b rom tape)))
 :hints (("Goal" :use ((:instance m5d-outside-plan-preserves (banks *m5d-private-banks*)
                                 (dirty *m5d-private*) (plan (m5d-remainder pos)))
                       (:instance m5d-checked-plan-transfer (dirty *m5d-private*) (plan (m5d-remainder pos))))))))
(defthm m5d-position-erases-old-head-scratch
 (implies (m5d-agree *m5d-head-writes* a b)
          (m5d-agree *m5d-private* (tp-run-plan (tp-position pos) a rom tape) (tp-run-plan (tp-position pos) b rom tape)))
 :hints (("Goal" :use ((:instance m5d-remainder-preserves-private
                          (a (tp-run-plan (m5d-entry pos) a rom tape))
                          (b (tp-run-plan (m5d-entry pos) b rom tape)))
                       (:instance m5d-run-plan-append (a (m5d-entry pos)) (b (m5d-remainder pos)) (ram a))
                       (:instance m5d-run-plan-append (a (m5d-entry pos)) (b (m5d-remainder pos)) (ram b)))
                 :in-theory (disable m5d-run-plan-append))))
(local (defthm m5d-position-preserves-head-agreement
 (implies (m5d-agree *m5d-head-writes* a b)
          (m5d-agree *m5d-head-writes* (tp-run-plan (tp-position pos) a rom tape) (tp-run-plan (tp-position pos) b rom tape)))
 :hints (("Goal" :use ((:instance m5d-agreement-monotone (dirty *m5d-private*) (larger *m5d-head-writes*)
                     (a (tp-run-plan (tp-position pos) a rom tape)) (b (tp-run-plan (tp-position pos) b rom tape))))))))
(defthm m5d-tied-head-overwrites-its-scratch
 (implies (m5d-agree *m5d-head-writes* a b)
          (m5d-agree nil (tp-run-plan (tp-head pos) a rom tape) (tp-run-plan (tp-head pos) b rom tape)))
 :hints (("Goal" :use ((:instance m5d-canonical-transfer (dirty *m5d-head-writes*) (plan (tp-head pos)))
                       (:instance m5d-checked-plan-transfer (dirty *m5d-head-writes*) (plan (tp-head pos)))))))
(local (defun m5d-cache-induction (pos count a b rom tape)
 (if (zp count) (list a b)
   (m5d-cache-induction (1+ pos) (1- count) (tp-run-plan (tp-position pos) a rom tape)
                                            (tp-run-plan (tp-position pos) b rom tape) rom tape))))
(defthm m5d-continuation-erases-prior-head
 (implies (m5d-agree *m5d-head-writes* a b)
          (m5d-agree nil (tp-run-plan (tp-plan pos count) a rom tape) (tp-run-plan (tp-plan pos count) b rom tape)))
 :hints (("Goal" :induct (m5d-cache-induction pos count a b rom tape)
                 :expand ((tp-plan pos count)))))
; Reopen the RAM retained by the service after its previous tied vocabulary
; head. Append any suffix, resume at the old length, and obtain the same
; winner as a fresh execution at position zero on the entire extended tape.
(defthm m5d-cached-winner-equals-fresh-greedy
  (let ((retained (tp-run-plan (tp-plan 0 (len prefix)) nil rom prefix))
        (whole (append prefix suffix)))
    (equal (tp-read '(:winner) (tp-run-plan (tp-plan (len prefix) (len suffix)) retained rom whole) rom whole)
           (tp-greedy rom whole)))
  :hints (("Goal" :use ((:instance m5d-plan-split (pos 0) (old (len prefix)) (more 0))
                        (:instance m5d-fresh-greedy-from-positional-prefix (tape prefix))
                        (:instance m5d-equal-read (dirty nil) (addr '(:winner)) (tape (append prefix suffix))
                          (a (tp-run-plan (tp-plan (len prefix) (len suffix))
                              (tp-run-plan (tp-plan 0 (len prefix)) nil rom prefix) rom (append prefix suffix)))
                          (b (tp-run-plan (tp-plan (len prefix) (len suffix))
                              (tp-run-plan (m5d-positions 0 (len prefix)) nil rom prefix) rom (append prefix suffix)))))
                   :expand ((tp-plan (len prefix) 0))
                   :in-theory (enable (:e m5d-key))))
  :rule-classes nil)
