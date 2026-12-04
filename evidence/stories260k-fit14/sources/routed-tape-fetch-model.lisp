(in-package "ACL2")
(include-book "routed-service-tape-model" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "kv-clock-source" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (defthmd m5ds-winner-is-always-an-integer
 (integerp (tp-read '(:winner) ram rom tape))
 :hints (("Goal" :in-theory (e/d (tp-read) (tp-get))))))
(defthmd m5ds-original-service-commit-produces-an-integer-token
 (implies (m5ds-commit rom s) (integerp (cadr (m5ds-commit rom s))))
 :hints (("Goal" :in-theory (e/d (m5ds-commit tp-engine m5ds-winner-is-always-an-integer)
   (tp-read tp-decode tp-transaction tp-write tp-get tp-set tp-slot tp-count tp-reads tp-reply)) :do-not-induct t)))
(local (defthmd m5ds-integer-append-one
 (implies (and (integer-listp tape) (integerp token)) (integer-listp (append tape (list token))))
 :hints (("Goal" :induct (len tape) :in-theory (enable integer-listp)))))
(defthmd m5ds-all-original-service-phases-preserve-tape-token-integrality
 (implies (integer-listp (tp-get :tape ref)) (integer-listp (tp-get :tape (m5ds-next pins edge rom ref))))
 :hints (("Goal" :use ((:instance m5ds-reference-append-and-running-commit-are-the-only-new-tape-words (s ref))
     (:instance m5ds-original-service-commit-produces-an-integer-token (s (m5ds-serial-prepared (cadr pins) ref))))
    :in-theory (union-theories '(m5ds-integer-append-one (:e integer-listp) (:t tp-token)) (theory 'minimal-theory)) :do-not-induct t)))
(defthmd m5ds-selected-valid-tape-word-is-an-integer
 (implies (and (integer-listp tape) (natp n) (< n (len tape))) (integerp (nth n tape)))
 :hints (("Goal" :induct (nth n tape) :in-theory (enable integer-listp nth))))
(local (defthmd m5ds-valid-original-index-is-natural
 (implies (m5d-engine-valid rom ref) (natp (tp-get :index ref))) :hints (("Goal" :in-theory (enable m5d-engine-valid)))))
(defthmd m5ds-the-live-pipeline-transaction-is-the-original-decoded-cursor-operation
 (let ((h (list 1 0 pc age i j k ell pos limit)))
  (implies (and (m5d-live-coordinate-p pc age i j k ell pos limit) (m5d-engine-valid rom ref)
                (equal (m5d-reference-cursor ref) (m5d-logical-cursor h)))
    (and (equal (tp-get :age ref) age)
         (equal (m5d-inflight rom ref) (m5d-cursor-transaction pc i j k ell pos (tp-get :ram ref) rom (tp-get :tape ref))))))
 :hints (("Goal" :use (m5ds-valid-original-index-is-natural m5d-source-current-block-and-extents)
   :in-theory (e/d (m5d-live-coordinate-p m5d-inflight m5d-reference-cursor m5d-logical-cursor m5d-pc-index m5d-pc-dim
       m5d-within-block m5d-body-width m5d-cursor-transaction)
      (m5d-source-block m5d-remaining-plan m5d-layout m5d-flat-index m5d-hardware-coordinate-p m5d-engine-valid
       m5d-pc-slot tp-get tp-transaction tp-decode)) :do-not-induct t)))
(local (defthm m5ds-fetch-get-set
 (equal (tp-get k (tp-set h v s)) (if (equal h k) v (tp-get k s)))
 :hints (("Goal" :induct (put-assoc-equal h v s) :in-theory (enable tp-get tp-set)))))
(local (defthmd m5ds-engine-issues-the-sampled-transaction-at-age-zero
 (implies (equal (tp-get :age s) 0) (equal (tp-get :txn (mv-nth 0 (tp-engine rom s))) (m5d-inflight rom s)))
 :hints (("Goal" :in-theory (e/d (tp-engine m5d-inflight tp-slot) (tp-get tp-set tp-transaction tp-decode tp-write tp-read tp-reply
       tp-reads tp-count)) :do-not-induct t))))
(local (defthmd m5ds-sampled-inflight-does-not-change-during-serial-front-preparation
 (equal (m5d-inflight rom (m5ds-serial-prepared rx ref)) (m5d-inflight rom ref))
 :hints (("Goal" :in-theory (union-theories '(m5d-inflight m5ds-serial-preparation-preserves-original-engine-registers (:e member-equal))
        (theory 'minimal-theory))))))
(defthmd m5ds-the-original-serial-service-captures-the-real-inflight-transaction-at-age-zero
 (implies (and (equal (m5ds-phase pins ref) :run) (equal (tp-get :age ref) 0))
  (equal (tp-get :txn (m5ds-next pins edge rom ref)) (m5d-inflight rom ref)))
 :hints (("Goal" :use ((:instance m5ds-original-cycle-on-a-running-clock-is-precisely-the-prepared-engine (s ref))
    (:instance m5ds-engine-issues-the-sampled-transaction-at-age-zero (s (m5ds-serial-prepared (cadr pins) ref))))
  :in-theory (union-theories '(m5ds-serial-preparation-preserves-original-engine-registers (:e member-equal)
         m5ds-sampled-inflight-does-not-change-during-serial-front-preparation) (theory 'minimal-theory)) :do-not-induct t)))
