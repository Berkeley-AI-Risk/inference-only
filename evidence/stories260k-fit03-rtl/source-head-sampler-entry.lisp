(in-package "SV")
(include-book "source-sampler-score-inputs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-score-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-score-order"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s03-sampler-observed-write-indices (controls)
  (if (endp controls) nil
    (let ((ports (cddddr (car controls))))
      (if (equal (car ports) 1)
          (cons (cadr ports) (s03-sampler-observed-write-indices (cdr controls)))
        (s03-sampler-observed-write-indices (cdr controls))))))

(defun s03-sampler-observed-write-scores (controls)
  (if (endp controls) nil
    (let ((ports (cddddr (car controls))))
      (if (equal (car ports) 1)
          (cons (caddr ports) (s03-sampler-observed-write-scores (cdr controls)))
        (s03-sampler-observed-write-scores (cdr controls))))))

(defun s03-score-capture-controls-valid-p (controls)
  (if (endp controls) t
    (let ((ports (cddddr (car controls))))
      (and (s03-released-score-input-p (car controls))
           (implies (and (equal (car ports) 1) (equal (cadr ports) 511))
             (endp (cdr controls)))
           (s03-score-capture-controls-valid-p (cdr controls))))))

(local (defun s03-observed-score-order-induction (controls index)
  (if (endp controls) index
    (s03-observed-score-order-induction (cdr controls)
      (if (equal (car (cddddr (car controls))) 1) (1+ index) index)))))

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm s03-measured-score-list-and-index-list-have-the-same-length
  (equal (len (s03-sampler-observed-write-indices controls))
         (len (s03-sampler-observed-write-scores controls)))
  :hints (("Goal" :induct (s03-sampler-observed-write-scores controls)))))

(defthmd s03-a-released-measured-score-window-with-consecutive-indices-loads-its-observed-words
  (let ((writing (s03-sampler-observed-write-indices controls)))
    (implies (and (s03-score-capture-controls-valid-p controls)
                  (s03-score-indices-in-order-p writing index)
                  (natp index) (<= (+ index (len writing)) 512))
      (s03-ordered-score-inputs-p controls (s03-sampler-observed-write-scores controls) index)))
  :hints (("Goal" :induct (s03-observed-score-order-induction controls index)
           :in-theory (disable s03-released-score-input-p))))

(defthm stories260k-fit03-the-complete-measured-score-window-establishes-the-numerical-sampler-entry
  (let* ((controls (s03-sampler-contact-history pins prior common))
         (indices (s03-sampler-observed-write-indices controls))
         (scores (s03-sampler-observed-write-scores controls))
         (saved (s03-service-sampler-state prior))
         (after (car (last (s03-sampler-saved-state-history pins prior common)))))
    (implies (and (consp controls) (s03-score-capture-controls-valid-p controls)
                  (s03-score-indices-in-order-p indices 0) (equal (len indices) 512)
                  (equal (car saved) 0) (s03-score-words-p scores)
                  (unsigned-byte-p 64 (nth 13 after)) (unsigned-byte-p 64 (nth 14 after)))
      (s03-local-sampling-entry-p scores after)))
  :hints (("Goal"
           :use ((:instance s03-a-released-measured-score-window-with-consecutive-indices-loads-its-observed-words
                            (controls (s03-sampler-contact-history pins prior common)) (index 0))
                 (:instance stories260k-fit03-a-measured-released-score-stream-clocks-the-supplied-words-into-the-sampler
                            (scores (s03-sampler-observed-write-scores (s03-sampler-contact-history pins prior common))))
                 (:instance stories260k-fit03-complete-score-load-establishes-the-local-sampling-entry-with-defined-seed-words
                            (words (s03-sampler-observed-write-scores (s03-sampler-contact-history pins prior common)))
                            (saved (s03-service-sampler-state prior)))
                 (:instance s03-source-and-local-sampler-clock-vectors-have-the-declared-four-state-widths (env prior)))
           :in-theory (union-theories '(s03-measured-score-list-and-index-list-have-the-same-length
                                       (:e binary-+) (:e natp) (:e equal) (:e not))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
