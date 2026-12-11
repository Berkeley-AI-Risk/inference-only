(in-package "SV")
(include-book "source-sampled-reusable-history-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(defun-sk s03-ready-history-has-a-progressing-service-prefix-p (pins prior edge ghost reference uart rom)
  (exists (used rest next-uart)
    (and (consp used) (s03-sampled-service-prefix-p pins used rest prior edge ghost reference next-uart rom))))

(defun-sk s03-every-ready-history-has-a-progressing-service-prefix-p (rom)
  (forall (pins prior edge ghost reference uart)
    (implies (and (consp pins) (acl2::tp-pins-p pins) (natp edge)
                  (s03-sampled-continuation-ready-p prior ghost reference uart rom))
      (s03-ready-history-has-a-progressing-service-prefix-p pins prior edge ghost reference uart rom))))

(defun-sk s03-ready-histories-through-length-agree-p (limit rom)
  (forall (pins prior edge ghost reference uart)
    (implies (and (<= (len pins) limit) (acl2::tp-pins-p pins) (natp edge)
                  (s03-sampled-continuation-ready-p prior ghost reference uart rom))
      (s03-source-and-reference-clocks-agree-p pins prior edge ghost rom reference))))

(local (defthmd s03-adding-a-pin-to-a-proper-prefix-keeps-the-tail-strictly-below-the-bound
  (implies (and (equal (append used rest) pins) (consp used) (<= (len pins) (1+ limit)))
    (<= (len rest) limit))
  :hints (("Goal" :expand ((len used)) :in-theory (enable acl2::len-of-append)))))

(local (defthmd s03-a-progressing-service-prefix-reduces-agreement-to-the-smaller-ready-history
  (implies (and (consp used) (<= (len pins) (1+ limit))
                (s03-ready-histories-through-length-agree-p limit rom)
                (s03-sampled-service-prefix-p pins used rest prior edge ghost reference next-uart rom))
    (s03-source-and-reference-clocks-agree-p pins prior edge ghost rom reference))
  :hints (("Goal"
           :use ((:instance s03-adding-a-pin-to-a-proper-prefix-keeps-the-tail-strictly-below-the-bound)
                 (:instance s03-source-and-reference-clock-agreement-composes-across-an-exact-pin-prefix
                            (prefix used) (suffix rest) (source prior))
                 (:instance s03-ready-histories-through-length-agree-p-necc
                            (pins rest)
                            (prior (car (s03-source-and-reference-state-after-clocks used prior edge ghost rom reference)))
                            (edge (cadr (s03-source-and-reference-state-after-clocks used prior edge ghost rom reference)))
                            (ghost (caddr (s03-source-and-reference-state-after-clocks used prior edge ghost rom reference)))
                            (reference (cadddr (s03-source-and-reference-state-after-clocks used prior edge ghost rom reference)))
                            (uart next-uart)))
           :expand ((:free (source at owner latest)
                      (s03-source-and-reference-clocks-agree-p rest source at owner rom latest)))
           :in-theory (union-theories '(s03-sampled-service-prefix-p endp (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-reducing-the-longer-history-yields-agreement-when-all-shorter-ready-histories-agree
  (implies (and (s03-every-ready-history-has-a-progressing-service-prefix-p rom)
                (s03-ready-histories-through-length-agree-p limit rom)
                (<= (len pins) (1+ limit)) (acl2::tp-pins-p pins) (natp edge)
                (s03-sampled-continuation-ready-p prior ghost reference uart rom))
    (s03-source-and-reference-clocks-agree-p pins prior edge ghost rom reference))
  :hints (("Goal"
           :use (s03-every-ready-history-has-a-progressing-service-prefix-p-necc
                 (:instance s03-a-progressing-service-prefix-reduces-agreement-to-the-smaller-ready-history
                            (used (mv-nth 0 (s03-ready-history-has-a-progressing-service-prefix-p-witness pins prior edge ghost reference uart rom)))
                            (rest (mv-nth 1 (s03-ready-history-has-a-progressing-service-prefix-p-witness pins prior edge ghost reference uart rom)))
                            (next-uart (mv-nth 2 (s03-ready-history-has-a-progressing-service-prefix-p-witness pins prior edge ghost reference uart rom)))))
           :expand ((s03-source-and-reference-clocks-agree-p pins prior edge ghost rom reference))
           :in-theory (union-theories '(s03-ready-history-has-a-progressing-service-prefix-p endp (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-empty-ready-history-bound-has-no-observable-clocks
  (implies (<= (len pins) 0) (not (consp pins)))
  :hints (("Goal" :expand ((len pins)) :in-theory (enable len)))))

(local (defthmd s03-all-ready-histories-of-length-zero-agree
  (s03-ready-histories-through-length-agree-p 0 rom)
  :hints (("Goal"
           :use ((:instance s03-the-empty-ready-history-bound-has-no-observable-clocks
                            (pins (mv-nth 0 (s03-ready-histories-through-length-agree-p-witness 0 rom)))))
           :expand ((s03-ready-histories-through-length-agree-p 0 rom)
                    (:free (pins prior edge ghost reference)
                      (s03-source-and-reference-clocks-agree-p pins prior edge ghost rom reference)))
           :in-theory (union-theories '(endp (:e <) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defun s03-induct-through-pin-lengths (limit)
  (if (zp limit) nil (s03-induct-through-pin-lengths (1- limit)))))

(make-event
  (b* ((next '(s03-ready-histories-through-length-agree-p-witness limit rom))
       (actuals (loop$ for pair in '((pins . 0) (prior . 1) (edge . 2) (ghost . 3) (reference . 4) (uart . 5))
                   collect (list (car pair) `(mv-nth ,(cdr pair) ,next)))))
    `(defthmd s03-a-proved-progressing-service-prefix-at-each-ready-state-yields-all-finite-ready-histories
       (implies (and (natp limit) (s03-every-ready-history-has-a-progressing-service-prefix-p rom))
         (s03-ready-histories-through-length-agree-p limit rom))
       :hints (("Goal"
                :induct (s03-induct-through-pin-lengths limit)
                :in-theory (union-theories '((:induction s03-induct-through-pin-lengths) zp natp)
                                           (theory 'minimal-theory)))
               ("Subgoal *1/2"
                :use ((:instance s03-reducing-the-longer-history-yields-agreement-when-all-shorter-ready-histories-agree
                                 (limit (1- limit)) ,@actuals))
                :expand ((s03-ready-histories-through-length-agree-p limit rom))
                :in-theory (union-theories '(natp zp acl2::fold-consts-in-+ (:e equal) (:e binary-+))
                                           (theory 'minimal-theory))
                :do-not-induct t)
               ("Subgoal *1/1"
                :use s03-all-ready-histories-of-length-zero-agree
                :in-theory (union-theories '(natp zp (:e equal)) (theory 'minimal-theory))
                :do-not-induct t)))))
