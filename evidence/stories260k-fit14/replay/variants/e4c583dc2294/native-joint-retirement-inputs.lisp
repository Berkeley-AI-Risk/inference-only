; Recover the all-site arithmetic window from the real service clock samples.
(in-package "SV")

(include-book "native-joint-retirement-window" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-intake-writeback-stores" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-fetch-cursor" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(defund s14-retirement-tick-count (pc)
  (cond ((member-equal pc *s14-root-sites*) 23)
        ((member-equal pc *s14-div-sites*) 64)
        (t 0)))

(local
 (defund s14-retirement-site-uses-its-selected-window-p (pc)
   (let ((age (car (s14-effect-store-site pc))))
     (cond ((member-equal pc *s14-fast-certified-sites*)
            (and (equal age 7) (equal (s14-retirement-tick-count pc) 0)))
           ((member-equal pc *s14-native-product-clock-sites*)
            (and (equal age 7) (equal (s14-retirement-tick-count pc) 0)))
           ((member-equal pc (append *s14-root-sites* *s14-div-sites*))
            (and (equal age 127)
                 (equal (s14-retirement-tick-count pc)
                        (if (s14-iterative-root-site-p pc) 23 64))))
           (t nil)))))

(local
 (defun s14-retirement-sites-use-their-selected-windows-p (pcs)
   (if (endp pcs) t
     (and (s14-retirement-site-uses-its-selected-window-p (car pcs))
          (s14-retirement-sites-use-their-selected-windows-p (cdr pcs))))))

(local (assert-event (s14-retirement-sites-use-their-selected-windows-p
                       (s14-native-enable-site-range 104))))

(local
 (defthmd s14-retirement-window-member-is-an-original-site
   (implies (and (natp pc) (natp n) (< pc n))
     (member-equal pc (s14-native-enable-site-range n)))
   :hints (("Goal" :induct (s14-native-enable-site-range n)
     :in-theory (enable s14-native-enable-site-range member-equal natp)))))

(local
 (defthmd s14-enumerated-retirement-site-uses-its-selected-window
   (implies (and (member-equal pc pcs)
                 (s14-retirement-sites-use-their-selected-windows-p pcs))
     (s14-retirement-site-uses-its-selected-window-p pc))
   :hints (("Goal" :induct (s14-retirement-sites-use-their-selected-windows-p pcs)
     :in-theory (union-theories '(s14-retirement-sites-use-their-selected-windows-p
           member-equal endp car-cons cdr-cons)
        (theory 'minimal-theory))))))

(local
 (defthmd s14-retirement-site-is-in-the-certified-tick-domain
   (let ((age (car (s14-effect-store-site pc))))
     (implies (and (natp pc) (< pc 104))
       (and (natp (s14-retirement-tick-count pc))
            (<= (+ 3 (s14-retirement-tick-count pc)) age)
            (<= 3 age)
            (posp age)
            (s14-retirement-site-uses-its-selected-window-p pc))))
   :hints (("Goal"
     :use ((:instance s14-retirement-window-member-is-an-original-site (n 104))
           (:instance s14-enumerated-retirement-site-uses-its-selected-window
             (pcs (s14-native-enable-site-range 104))))
     :in-theory (union-theories '(s14-retirement-site-uses-its-selected-window-p
           (:e s14-retirement-sites-use-their-selected-windows-p) (:e s14-native-enable-site-range)
           (:e natp) (:e posp) (:e equal) (:e <) (:e binary-+))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthm s14-a-true-list-of-four-samples-is-the-four-real-hold-clocks
   (implies (and (true-listp holds) (equal (len holds) 4))
     (equal holds (list (nth 0 holds) (nth 1 holds) (nth 2 holds) (nth 3 holds))))
   :rule-classes nil
   :hints (("Goal"
     :expand ((len holds) (len (cdr holds)) (len (cddr holds))
              (len (cdddr holds)) (len (cddddr holds)))
     :do-not-induct t))))

(defthmd s14-sampled-slot-supplies-the-fitted-retirement-clock-and-engine-window
  (b* (((list entry & samples) witness)
       (view (m5d-vg-cursor-view prior))
       (pc (nth 2 view))
       (count (s14-retirement-tick-count pc))
       (ticks (take count (cdddr samples)))
       (holds (nthcdr count (cdddr samples)))
       (issue (s14-intake-age-two-state entry (car samples) (cadr samples))))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (s14-scratch-original-write-clock rom ref)
                  (s14-fitted-slot-history-p witness prior ref)
                  (s14-reached-arithmetic-interval-p prior (list rx)))
      (and (equal (s14-intake-writeback-prior
                    entry (car samples) (cadr samples) (caddr samples) ticks holds)
                  prior)
           (s14-reached-arithmetic-interval-p
             issue (cons (caddr samples) (append ticks (append holds (list rx)))))
           (cond ((member-equal pc *s14-fast-certified-sites*)
                  (and (equal ticks nil) (equal (len holds) 4)))
                 ((member-equal pc *s14-native-product-clock-sites*)
                  (and (equal ticks nil)
                       (equal holds (list (nth 0 holds) (nth 1 holds) (nth 2 holds) (nth 3 holds)))))
                 ((member-equal pc (append *s14-root-sites* *s14-div-sites*))
                  (and (equal (len ticks) (if (s14-iterative-root-site-p pc) 23 64))
                       (equal (len holds) (if (s14-iterative-root-site-p pc) 101 60))))
                 (t nil)))))
  :hints (("Goal"
    :use (s14-intake-running-write-clock-is-the-fitted-retirement-age
          (:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
            (pins (list 1 rx)))
          (:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
            (pins (list 1 rx)))
          (:instance s14-retirement-site-is-in-the-certified-tick-domain
            (pc (nth 2 (m5d-vg-cursor-view prior))))
          (:instance s14-reached-slot-samples-reconstruct-the-actual-fitted-retirement-prior
            (tick-count (s14-retirement-tick-count (nth 2 (m5d-vg-cursor-view prior)))))
          (:instance s14-reached-slot-samples-have-the-selected-tick-and-hold-lengths
            (tick-count (s14-retirement-tick-count (nth 2 (m5d-vg-cursor-view prior)))))
          (:instance s14-reached-slot-samples-and-current-clock-qualify-the-retirement-window
            (tick-count (s14-retirement-tick-count (nth 2 (m5d-vg-cursor-view prior)))))
          (:instance s14-a-true-list-of-four-samples-is-the-four-real-hold-clocks
            (holds (nthcdr (s14-retirement-tick-count (nth 2 (m5d-vg-cursor-view prior)))
                           (cdddr (caddr witness))))))
    :in-theory (union-theories '(s14-retirement-site-uses-its-selected-window-p
           acl2::take-of-zero (:e binary-+) (:e unary--) (:e <) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
