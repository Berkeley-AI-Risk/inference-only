(in-package "ACL2")
(include-book "reference-sampled-released-slot-split"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(defthmd s03-splitting-a-binary-history-at-a-true-prefix-preserves-binary-pins-on-both-sides
  (implies (true-listp prefix)
    (equal (tp-pins-p (append prefix suffix))
           (and (tp-pins-p prefix) (tp-pins-p suffix))))
  :hints (("Goal" :induct (len prefix)
           :in-theory (enable len tp-pins-p true-listp))))

(defthm s03-a-pin-prefix-of-at-least-three-clocks-splits-at-fetch-wait-and-issue
  (implies (and (true-listp pins) (<= 3 (len pins)))
    (and (equal (append (list (car pins) (cadr pins) (caddr pins)) (cdddr pins)) pins)
         (true-listp (cdddr pins))
         (equal (len (cdddr pins)) (- (len pins) 3))))
  :rule-classes nil
  :hints (("Goal"
           :cases ((consp pins) (consp (cdr pins)) (consp (cddr pins)))
           :in-theory (enable len true-listp)
           :do-not-induct t)))

(local (defthmd s03-a-one-pin-true-list-is-the-singleton-of-its-first-pin
  (implies (and (true-listp xs) (equal (len xs) 1))
    (equal (list (car xs)) xs))
  :hints (("Goal" :expand ((len xs) (len (cdr xs)))
           :in-theory (enable len true-listp)
           :do-not-induct t))))

(local (defthmd s03-a-nonempty-true-list-splits-before-its-single-final-pin
  (let* ((prefix-length (1- (len pins)))
         (prefix (take prefix-length pins))
         (last (nthcdr prefix-length pins)))
    (implies (and (true-listp pins) (consp pins))
      (and (true-listp prefix)
           (equal (len prefix) prefix-length)
           (equal (append prefix (list (car last))) pins))))
  :hints (("Goal"
           :use ((:instance append-of-take-and-nthcdr (n (1- (len pins))) (x pins))
                 (:instance s03-a-one-pin-true-list-is-the-singleton-of-its-first-pin
                            (xs (nthcdr (1- (len pins)) pins))))
           :expand ((len pins))
           :in-theory (e/d (len) (nthcdr take append-of-take-and-nthcdr car-of-nthcdr))
           :do-not-induct t))))

(defthm s03-a-complete-pin-slot-splits-at-the-three-intake-clocks-and-final-retirement
  (let* ((after-issue (cdddr pins))
         (hold-count (- (len pins) 4))
         (hold (take hold-count after-issue))
         (retire (car (nthcdr hold-count after-issue))))
    (implies (and (true-listp pins) (<= 4 (len pins)))
      (and (equal (append (append (list (car pins) (cadr pins) (caddr pins)) hold) (list retire)) pins)
           (true-listp hold)
           (equal (len hold) hold-count))))
  :rule-classes nil
  :hints (("Goal"
           :use (s03-a-pin-prefix-of-at-least-three-clocks-splits-at-fetch-wait-and-issue
                 (:instance s03-a-nonempty-true-list-splits-before-its-single-final-pin (pins (cdddr pins))))
           :in-theory (e/d (len append)
                           (take nthcdr car-of-nthcdr nthcdr-of-cons take-of-append))
           :do-not-induct t)))
