; Divide a reached instruction slot into intake, issue, ticks, and holds.
(in-package "SV")

(include-book "native-joint-slot-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-intake-writeback-slots" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthmd s14-three-sampled-edges-have-three-list-cells
   (implies (<= 3 (len samples))
     (and (consp samples) (consp (cdr samples)) (consp (cddr samples))))
   :hints (("Goal"
     :expand ((len samples) (len (cdr samples)) (len (cddr samples)))
     :do-not-induct t))))

(local
 (defthmd s14-three-sampled-edges-reach-the-post-issue-suffix
   (implies (<= 3 (len samples))
     (equal (s14-native-arithmetic-history entry samples)
            (s14-native-arithmetic-history
              (s14-public-native-high (s14-intake-age-two-state entry
                                       (car samples) (cadr samples))
                                      1 (caddr samples))
              (cdddr samples))))
   :hints (("Goal"
     :use (s14-three-sampled-edges-have-three-list-cells)
     :in-theory (union-theories '(s14-intake-age-two-state endp car-cons cdr-cons)
        (theory 'minimal-theory))
     :expand ((s14-native-arithmetic-history entry samples)
              (s14-native-arithmetic-history
                (s14-public-native-high entry 1 (car samples)) (cdr samples))
              (s14-native-arithmetic-history
                (s14-public-native-high
                  (s14-public-native-high entry 1 (car samples)) 1 (cadr samples))
                (cddr samples)))
     :do-not-induct t))))

(defthmd s14-reached-slot-samples-reconstruct-the-actual-fitted-retirement-prior
  (b* (((list entry & samples) witness)
       (tail (cdddr samples))
       (ticks (take tick-count tail))
       (holds (nthcdr tick-count tail)))
    (implies (and (acl2::tp-get :plan ref)
                  (posp (acl2::tp-get :age ref))
                  (<= 3 (acl2::tp-get :age ref))
                  (s14-fitted-slot-history-p witness prior ref)
                  (natp tick-count) (<= tick-count (len tail)))
      (equal (s14-intake-writeback-prior
               entry (car samples) (cadr samples) (caddr samples) ticks holds)
             prior)))
  :hints (("Goal"
    :use ((:instance s14-three-sampled-edges-reach-the-post-issue-suffix
             (entry (car witness)) (samples (caddr witness)))
          (:instance acl2::append-of-take-and-nthcdr
             (acl2::n tick-count) (acl2::x (cdddr (caddr witness))))
          (:instance s14-fitted-slot-arithmetic-history-appends
             (entry (s14-public-native-high
                      (s14-intake-age-two-state (car witness)
                        (car (caddr witness)) (cadr (caddr witness)))
                      1 (caddr (caddr witness))))
             (a (take tick-count (cdddr (caddr witness))))
             (b (nthcdr tick-count (cdddr (caddr witness))))))
    :in-theory (union-theories '(s14-fitted-slot-history-p s14-intake-writeback-prior
          acl2::nfix-when-natp natp posp (:e equal) (:e <) (:type-prescription len))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-slot-samples-have-the-selected-tick-and-hold-lengths
  (b* (((list & & samples) witness)
       (tail (cdddr samples))
       (ticks (take tick-count tail))
       (holds (nthcdr tick-count tail))
       (age (acl2::tp-get :age ref)))
    (implies (and (acl2::tp-get :plan ref) (posp age) (<= 3 age)
                  (s14-fitted-slot-history-p witness prior ref)
                  (natp tick-count) (<= (+ 3 tick-count) age))
      (and (<= tick-count (len tail))
           (equal (len ticks) tick-count)
           (equal (len holds) (- age (+ 3 tick-count)))
           (true-listp holds))))
  :hints (("Goal"
    :use ((:instance s14-three-sampled-edges-have-three-list-cells
                     (samples (caddr witness))))
    :expand ((len (caddr witness)) (len (cdr (caddr witness))) (len (cddr (caddr witness))))
    :in-theory (union-theories '(s14-fitted-slot-history-p
          acl2::len-of-take acl2::len-of-nthcdr acl2::true-listp-of-nthcdr
          acl2::nfix-when-natp acl2::nfix-when-not-natp natp posp
          (:e equal) (:e <) (:e binary-+) (:type-prescription len))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-two-sampled-edges-are-the-prefix-of-the-completed-slot
   (implies (<= 3 (len samples))
     (equal (append (list (car samples) (cadr samples))
                    (append (cddr samples) (list rx)))
            (append samples (list rx))))
   :hints (("Goal"
     :use (s14-three-sampled-edges-have-three-list-cells)
     :expand ((append (list (car samples) (cadr samples)) (append (cddr samples) (list rx)))
              (append (list (cadr samples)) (append (cddr samples) (list rx)))
              (append samples (list rx)) (append (cdr samples) (list rx)))
     :in-theory (union-theories '(acl2::append-when-not-consp car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-no-arithmetic-samples-keep-the-prior-state
   (equal (s14-native-arithmetic-history prior nil) prior)
   :hints (("Goal"
     :in-theory (union-theories '(s14-native-arithmetic-history (:e endp))
        (theory 'minimal-theory))))))

(local
 (defthmd s14-arithmetic-interval-of-completed-slot-covers-issue-and-suffix
   (implies (and (<= 3 (len samples))
                 (s14-reached-arithmetic-interval-p entry (append samples (list rx))))
     (s14-reached-arithmetic-interval-p
       (s14-intake-age-two-state entry (car samples) (cadr samples))
       (cons (caddr samples) (append (cdddr samples) (list rx)))))
   :hints (("Goal"
     :use (s14-three-sampled-edges-have-three-list-cells
           s14-two-sampled-edges-are-the-prefix-of-the-completed-slot
           (:instance s14-reached-arithmetic-interval-splits-at-any-prefix
                (prior entry) (prefix (list (car samples) (cadr samples)))
                (suffix (append (cddr samples) (list rx)))))
     :expand ((s14-native-arithmetic-history entry (list (car samples) (cadr samples)))
              (s14-native-arithmetic-history
                (s14-public-native-high entry 1 (car samples)) (list (cadr samples)))
              (append (cddr samples) (list rx)))
     :in-theory (union-theories '(s14-no-arithmetic-samples-keep-the-prior-state
           s14-intake-age-two-state car-cons cdr-cons (:e endp))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-slot-samples-and-current-clock-qualify-the-retirement-window
  (b* (((list entry & samples) witness)
       (tail (cdddr samples))
       (ticks (take tick-count tail))
       (holds (nthcdr tick-count tail))
       (issue (s14-intake-age-two-state entry (car samples) (cadr samples))))
    (implies (and (acl2::tp-get :plan ref)
                  (posp (acl2::tp-get :age ref))
                  (<= 3 (acl2::tp-get :age ref))
                  (s14-fitted-slot-history-p witness prior ref)
                  (natp tick-count) (<= tick-count (len tail))
                  (s14-reached-arithmetic-interval-p prior (list rx)))
      (s14-reached-arithmetic-interval-p issue (cons (caddr samples)
         (append ticks (append holds (list rx)))))))
  :hints (("Goal"
    :use ((:instance s14-reached-arithmetic-interval-splits-at-any-prefix
             (prior (car witness)) (prefix (caddr witness)) (suffix (list rx)))
          (:instance s14-arithmetic-interval-of-completed-slot-covers-issue-and-suffix
             (entry (car witness)) (samples (caddr witness)))
          (:instance acl2::append-of-take-and-nthcdr
             (acl2::n tick-count) (acl2::x (cdddr (caddr witness))))
          (:instance acl2::associativity-of-append
             (acl2::a (take tick-count (cdddr (caddr witness))))
             (acl2::b (nthcdr tick-count (cdddr (caddr witness))))
             (acl2::c (list rx))))
    :in-theory (union-theories '(s14-fitted-slot-history-p posp natp
           acl2::nfix-when-natp (:e equal) (:e <) (:type-prescription len))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
