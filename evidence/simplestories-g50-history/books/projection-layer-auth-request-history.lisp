(in-package "SV")

(include-book "projection-layer-auth-ordinal" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-layer-queue-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-auth-admission-ticket (k outs)
  (cons (equal (fq468-owner-pin 'layer-seen k outs) 1)
        (fq468-auth-request-write-pin 'address-seen k outs)))

(defun fq468-auth-admission-tickets (n k outs)
  (if (zp n)
      nil
    (let ((rest (fq468-auth-admission-tickets (1- n) (+ 2 k) outs)))
      (if (equal (fq468-auth-queue-control-pin 'admit-seen k outs) 1)
          (cons (fq468-auth-admission-ticket k outs) rest)
        rest))))

(defun fq468-layer-addresses-of-auth-tickets (tickets)
  (if (endp tickets)
      nil
    (if (caar tickets)
        (cons (cdar tickets) (fq468-layer-addresses-of-auth-tickets (cdr tickets)))
      (fq468-layer-addresses-of-auth-tickets (cdr tickets)))))

(defun fq468-layer-auth-request-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-layer-auth-request-clock k envs outs)
         (fq468-layer-auth-request-window (1- n) (+ 2 k) envs outs))))

(defthm fq468-auth-admission-ticket-count-is-the-authenticated-admission-count
  (equal (len (fq468-auth-admission-tickets n k outs))
         (fq468-auth-transfer-count 'admit-seen n k outs))
  :hints (("Goal" :induct (fq468-auth-admission-tickets n k outs)
           :in-theory (disable fq468-auth-queue-control-pin fq468-auth-admission-ticket)
           :do-not '(generalize eliminate-destructors))))

(local (defun fq468-auth-ticket-rank-induct (rank n k outs)
  (if (zp n)
      nil
    (if (equal (fq468-auth-queue-control-pin 'admit-seen k outs) 1)
        (if (zp rank)
            nil
          (fq468-auth-ticket-rank-induct (1- rank) (1- n) (+ 2 k) outs))
      (fq468-auth-ticket-rank-induct rank (1- n) (+ 2 k) outs)))))

(defthm fq468-auth-admission-ticket-at-rank-is-the-observed-admission
  (implies (and (natp rank)
                (< rank (len (fq468-auth-admission-tickets n k outs))))
           (equal (nth rank (fq468-auth-admission-tickets n k outs))
                  (fq468-auth-admission-ticket
                   (fq468-after-clocks (fq468-auth-transfer-offset 'admit-seen n k rank outs) k)
                   outs)))
  :hints (("Goal" :induct (fq468-auth-ticket-rank-induct rank n k outs)
           :in-theory (e/d (fq468-auth-admission-tickets fq468-auth-transfer-count
                            fq468-auth-transfer-offset fq468-after-clocks nth)
                           (fq468-auth-queue-control-pin fq468-auth-admission-ticket))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(local (defthm fq468-layer-request-pop-contributes-the-address-of-a-layer-ticket
  (let* ((outs (fq468-outputs envs initst))
         (ticket (fq468-auth-admission-ticket k outs)))
    (implies (fq468-layer-auth-request-clock k envs outs)
             (and (equal (fq468-layer-q2-pin :request 'pop-seen k outs)
                         (if (and (equal (fq468-auth-queue-control-pin 'admit-seen k outs) 1)
                                  (car ticket)) 1 0))
                  (implies (equal (fq468-layer-q2-pin :request 'pop-seen k outs) 1)
                           (equal (fq468-layer-q2-outgoing :request k outs) (cdr ticket))))))
  :hints (("Goal"
           :use fq468-g50-layer-request-pop-is-a-shared-auth-admission-with-its-address
           :in-theory (e/d (fq468-auth-admission-ticket)
                           (fq468-outputs fq468-layer-auth-request-clock fq468-layer-q2-pin fq468-layer-q2-outgoing
                            fq468-auth-queue-control-pin fq468-owner-pin fq468-auth-request-write-pin))
           :do-not-induct t))))

(defthm fq468-g50-layer-request-dequeues-are-the-layer-owned-authenticated-admissions
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-layer-auth-request-window n k envs outs)
             (equal (fq468-layer-q2-accepted :request t n k outs)
                    (fq468-layer-addresses-of-auth-tickets (fq468-auth-admission-tickets n k outs)))))
  :hints (("Goal"
           :induct (fq468-layer-auth-request-window n k envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-layer-auth-request-clock fq468-auth-admission-ticket
                               fq468-auth-queue-control-pin fq468-layer-q2-pin fq468-layer-q2-outgoing)
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)
