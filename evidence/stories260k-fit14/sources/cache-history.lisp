(in-package "ACL2")
(include-book "cache-extension" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "std/lists/append" :dir :system))
(local (in-theory (disable tp-run-plan tp-run-block tp-transaction tp-decode tp-count tp-value tp-read
                           tp-args tp-write tp-address tp-index tp-get tp-plan tp-layers tp-layer
                           tp-rms tp-project tp-rope tp-attend tp-block tp-position tp-head m5d-plan-split
                           m5d-positions m5d-key m5d-lookup m5d-agree m5d-agree-necc (tau-system))))
(defun m5d-full-ram (rom tape) (tp-run-plan (tp-plan 0 (len tape)) nil rom tape))
(defun m5d-prefix-ram (rom tape) (tp-run-plan (m5d-positions 0 (len tape)) nil rom tape))
(defun m5d-resume-ram (rom prefix suffix retained)
  (tp-run-plan (tp-plan (len prefix) (len suffix)) retained rom (append prefix suffix)))

(local (defthm m5d-full-prefix-head
 (equal (m5d-full-ram rom prefix)
        (tp-run-plan (tp-head (1- (len prefix))) (m5d-prefix-ram rom prefix) rom prefix))
 :hints (("Goal" :use ((:instance m5d-plan-split (pos 0) (old (len prefix)) (more 0)))
                 :expand ((tp-plan (len prefix) 0))))))
(defthm m5d-full-extension-by-positions
  (equal (m5d-full-ram rom (append prefix suffix)) (m5d-resume-ram rom prefix suffix (m5d-prefix-ram rom prefix)))
  :hints (("Goal" :use ((:instance m5d-plan-split (pos 0) (old (len prefix)) (more (len suffix))))
                  :in-theory (disable m5d-full-prefix-head))))
(local (defthm m5d-agree-transitive
  (implies (and (m5d-agree dirty a b) (m5d-agree dirty b c)) (m5d-agree dirty a c))
  :hints (("Goal" :expand ((m5d-agree dirty a c)) :use ((:instance m5d-agree-necc (key (m5d-agree-witness dirty a c)))
                                                        (:instance m5d-agree-necc (a b) (b c) (key (m5d-agree-witness dirty a c))))))))
(local (defthm m5d-agree-symmetric
  (implies (m5d-agree dirty a b) (m5d-agree dirty b a))
  :hints (("Goal" :expand ((m5d-agree dirty b a)) :use ((:instance m5d-agree-necc (key (m5d-agree-witness dirty b a))))))))
(local (defthm m5d-prefix-agreement
 (implies (m5d-agree *m5d-head-writes* retained (m5d-full-ram rom prefix))
          (m5d-agree *m5d-head-writes* retained (m5d-prefix-ram rom prefix)))
 :hints (("Goal" :use ((:instance m5d-agree-transitive (dirty *m5d-head-writes*)
                           (a retained) (b (m5d-full-ram rom prefix)) (c (m5d-prefix-ram rom prefix)))
                       (:instance m5d-old-head-preserves-nonhead-cells
                            (pos (1- (len prefix))) (ram (m5d-prefix-ram rom prefix)) (tape prefix)))
                 :in-theory (disable m5d-prefix-ram m5d-full-ram m5d-agree-transitive m5d-agree-symmetric)))))
; On each cached completion every RAM cell agrees with the canonical
; from-scratch execution. This is strong enough to induct over further
; cached calls and to retain the computed K/V for subsequent extensions.
(defthm m5d-cached-extension-agrees-at-every-cell
 (implies (m5d-agree *m5d-head-writes* retained (m5d-full-ram rom prefix))
          (m5d-agree nil (m5d-resume-ram rom prefix suffix retained)
                          (m5d-full-ram rom (append prefix suffix))))
 :hints (("Goal" :use ((:instance m5d-continuation-erases-prior-head (pos (len prefix)) (count (len suffix))
                             (a retained) (b (m5d-prefix-ram rom prefix)) (tape (append prefix suffix)))
                        m5d-prefix-agreement)
                 :in-theory (disable m5d-full-ram m5d-prefix-ram m5d-prefix-agreement m5d-agree-transitive m5d-agree-symmetric m5d-full-prefix-head))))
(local (defthm m5d-resume-agrees-for-next-step
 (implies (m5d-agree *m5d-head-writes* retained (m5d-full-ram rom prefix))
          (m5d-agree *m5d-head-writes* (m5d-resume-ram rom prefix suffix retained) (m5d-full-ram rom (append prefix suffix))))
 :hints (("Goal" :use ((:instance m5d-agreement-monotone (dirty nil) (larger *m5d-head-writes*)
                            (a (m5d-resume-ram rom prefix suffix retained)) (b (m5d-full-ram rom (append prefix suffix))))
                        m5d-cached-extension-agrees-at-every-cell)
                 :in-theory (union-theories '((:e subsetp-equal)) (theory 'minimal-theory))))))
(defun m5d-cached-winners (segments rom prefix retained)
 (if (atom segments) nil
   (let* ((suffix (car segments)) (whole (append prefix suffix))
          (next (m5d-resume-ram rom prefix suffix retained)))
      (cons (tp-read '(:winner) next rom whole) (m5d-cached-winners (cdr segments) rom whole next)))))
(defun m5d-fresh-winners (segments rom prefix)
 (if (atom segments) nil
   (let ((whole (append prefix (car segments))))
     (cons (tp-greedy rom whole) (m5d-fresh-winners (cdr segments) rom whole)))))
(local (defthm m5d-one-resumed-winner
 (implies (m5d-agree *m5d-head-writes* retained (m5d-full-ram rom prefix))
     (equal (tp-read '(:winner) (m5d-resume-ram rom prefix suffix retained) rom (append prefix suffix))
            (tp-greedy rom (append prefix suffix))))
 :hints (("Goal" :use (m5d-cached-extension-agrees-at-every-cell
                       (:instance m5d-equal-read (dirty nil) (addr '(:winner))
                        (a (m5d-resume-ram rom prefix suffix retained)) (b (m5d-full-ram rom (append prefix suffix)))
                        (tape (append prefix suffix))))
                 :in-theory (e/d (tp-greedy m5d-full-ram) (m5d-full-extension-by-positions m5d-full-prefix-head m5d-prefix-ram
                     m5d-resume-ram m5d-cached-extension-agrees-at-every-cell m5d-agree-transitive m5d-agree-symmetric))))))
(defthm m5d-every-segment-winner-matches-full-evaluation
 (implies (m5d-agree *m5d-head-writes* retained (m5d-full-ram rom prefix))
          (equal (m5d-cached-winners segments rom prefix retained) (m5d-fresh-winners segments rom prefix)))
 :hints (("Goal" :induct (m5d-cached-winners segments rom prefix retained)
     :in-theory (disable m5d-full-ram m5d-prefix-ram m5d-resume-ram m5d-full-extension-by-positions
                         m5d-full-prefix-head m5d-agree-transitive m5d-agree-symmetric))))
(local (defthm m5d-empty-ram-base
  (m5d-agree *m5d-head-writes* nil (m5d-full-ram rom nil))
  :hints (("Goal" :use ((:instance m5d-old-head-preserves-nonhead-cells (pos -1) (ram nil) (tape nil))
                        (:instance m5d-agree-symmetric (dirty *m5d-head-writes*) (b nil)
                            (a (tp-run-plan (tp-head -1) nil rom nil))))
                  :in-theory (e/d (tp-plan) (m5d-full-prefix-head m5d-agree-symmetric m5d-agree-transitive))))))
(defthm m5d-all-cached-winners-from-reset
  (equal (m5d-cached-winners segments rom nil nil) (m5d-fresh-winners segments rom nil))
  :hints (("Goal" :use ((:instance m5d-every-segment-winner-matches-full-evaluation (prefix nil) (retained nil)))
           :in-theory (disable m5d-every-segment-winner-matches-full-evaluation m5d-full-ram
                               m5d-agree-transitive m5d-agree-symmetric)))
  :rule-classes nil)
