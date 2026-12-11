(in-package "SV")
(include-book "source-sampled-core-observer-probes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-scratch-transitions"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; Reuse the greedy source observer's destination-bank proof for the
; pre-head table. The address word is taken from the fit03 source probe.

(defun s03-issue-program-counters-below (n)
  (if (zp n)
      nil
    (cons (1- n) (s03-issue-program-counters-below (1- n)))))

(defthmd s03-each-in-range-natural-is-an-issue-program-counter-below-the-limit
  (implies (and (natp pc) (< pc (nfix n)))
           (member-equal pc (s03-issue-program-counters-below n)))
  :hints (("Goal" :induct (s03-issue-program-counters-below n)
           :in-theory (union-theories '(s03-issue-program-counters-below member-equal nfix natp zp
                                        endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defund s03-destination-key-from-its-issue-port (bank pre)
  (let ((ports (assoc-equal bank *s14-bank-address-ports*)))
    (if ports
        (s260-address-from-pins bank (s260-core-pin (caddr ports) pre))
      (list bank))))

(local (defun s03-issue-target-site-theorem-name (pc)
  (acl2::packn-pos (list 's03-issue-target-at- pc) 's03-issue-target-site-theorem-name)))

(local (defun s03-issue-target-site-events (pcs)
  (if (endp pcs)
      nil
    (let ((pc (car pcs)))
      (cons
        `(defthmd ,(s03-issue-target-site-theorem-name pc)
           (equal (s260-source-issue-target ,pc pre)
                  (s03-destination-key-from-its-issue-port (caadr (nth ,pc *s14-pc-insns*)) pre))
           :hints (("Goal" :do-not '(preprocess)
                    :in-theory (union-theories '(s260-source-issue-target s260-observed-destinations
                                                 s03-destination-key-from-its-issue-port
                                                 assoc-equal endp atom car-cons cdr-cons
                                                 (:e natp) (:e <) (:e nth)
                                                 (:e consp) (:e cons) (:e equal) (:e car) (:e cdr))
                                               (theory 'minimal-theory)))))
        (s03-issue-target-site-events (cdr pcs)))))))

(local (defun s03-issue-target-site-theorem-names (pcs)
  (if (endp pcs)
      nil
    (cons (s03-issue-target-site-theorem-name (car pcs))
          (s03-issue-target-site-theorem-names (cdr pcs))))))

(make-event
  (cons 'progn (s03-issue-target-site-events (s03-issue-program-counters-below 98))))

(make-event
  (let* ((pcs (s03-issue-program-counters-below 98))
         (lemmas (s03-issue-target-site-theorem-names pcs)))
    `(defthmd s03-the-issue-observer-selects-the-destination-bank-at-every-pre-head-site
       (implies (and (natp pc) (< pc 98))
                (equal (s260-source-issue-target pc pre)
                       (s03-destination-key-from-its-issue-port (caadr (nth pc *s14-pc-insns*)) pre)))
       :hints (("Goal" :do-not '(preprocess)
                :use ((:instance s03-each-in-range-natural-is-an-issue-program-counter-below-the-limit (n 98)))
                :in-theory (union-theories '(,@lemmas member-equal
                                             (:e s03-issue-program-counters-below) (:e nfix)
                                             (:e consp) (:e equal) endp atom car-cons cdr-cons)
                                           (theory 'minimal-theory)))))))

(defund s03-pre-head-issue-write-path (pc)
  (let ((ports (assoc-equal (caadr (nth pc *s14-pc-insns*)) *s14-bank-address-ports*)))
    (and ports (cons "core" (caddr ports)))))

(defund s03-pre-head-issue-write-address-form (pc)
  (s03-field-of-ordered-observation (s03-pre-head-issue-write-path pc)
     (s03-pre-head-measured-address-paths) (s03-pre-head-reference-address-words pc)))

(local (defun s03-pre-head-issue-address-paths-covered-p (count)
  (if (zp count)
      t
    (let ((path (s03-pre-head-issue-write-path (1- count))))
      (and (implies path
             (and (member-equal path (s03-pre-head-measured-address-paths))
                  (not (member-equal (make-svar :name path)
                                     (svex-alist-keys *s03-extra-core-effect-probe-equations*)))))
           (s03-pre-head-issue-address-paths-covered-p (1- count)))))))

(local (defthmd s03-coverage-of-pre-head-issue-address-paths-includes-each-smaller-site
  (let ((path (s03-pre-head-issue-write-path pc)))
    (implies (and (natp pc) (< pc (nfix count)) path
                  (s03-pre-head-issue-address-paths-covered-p count))
      (and (member-equal path (s03-pre-head-measured-address-paths))
           (not (member-equal (make-svar :name path) (svex-alist-keys *s03-extra-core-effect-probe-equations*))))))
  :hints (("Goal" :induct (s03-pre-head-issue-address-paths-covered-p count)
           :in-theory (e/d (s03-pre-head-issue-address-paths-covered-p)
                           (s03-pre-head-issue-write-path s03-pre-head-measured-address-paths
                            svex-alist-keys s260-address-output-paths))))))

(defthmd s03-the-issue-destination-address-port-is-an-original-work-probe-at-each-pre-head-site
  (let ((path (s03-pre-head-issue-write-path pc)))
    (implies (and (natp pc) (< pc 98) path)
      (and (member-equal path (s03-pre-head-measured-address-paths))
           (not (member-equal (make-svar :name path) (svex-alist-keys *s03-extra-core-effect-probe-equations*))))))
  :hints (("Goal"
           :use ((:instance s03-coverage-of-pre-head-issue-address-paths-includes-each-smaller-site (count 98)))
           :in-theory (union-theories '((:e s03-pre-head-issue-address-paths-covered-p) (:e nfix))
                                      (theory 'minimal-theory)))))
