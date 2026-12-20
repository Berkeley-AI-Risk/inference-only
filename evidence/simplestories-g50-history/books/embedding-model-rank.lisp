(in-package "SV")

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthm fq468-model-occupancy-cancels-the-intermediate-dispatch
  (implies (and (integerp requests) (integerp responses) (integerp admit)
                (integerp dispatch) (integerp retire) (equal owners (+ requests responses)))
           (equal (+ (- owners retire) admit)
                  (+ (+ (- requests dispatch) admit) (+ (- responses retire) dispatch))))
  :rule-classes nil)

; The owner FIFO order is the response queue followed by the undispatched
; request queue. A dispatch moves the first request to the response tail.
(defthm fq468-model-retained-owner-rank-splits-at-the-dispatch-boundary
  (implies (and (natp rank) (natp requests) (natp responses)
                (< rank (+ requests responses))
                (unsigned-byte-p 1 dispatch) (unsigned-byte-p 1 retire)
                (<= dispatch requests) (<= retire responses) (<= retire rank))
           (let* ((next-rank (- rank retire))
                  (next-responses (+ (- responses retire) dispatch)))
             (cond ((< rank responses)
                    (and (< next-rank next-responses)
                         (equal next-rank (- rank retire))))
                   ((and (equal dispatch 1) (equal rank responses))
                    (and (< next-rank next-responses)
                         (equal next-rank (- responses retire))))
                   (t (and (<= next-responses next-rank)
                           (equal (- next-rank next-responses)
                                  (- (- rank responses) dispatch))
                           (< (- next-rank next-responses) (- requests dispatch)))))))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-model-new-owner-rank-is-the-new-request-tail
  (implies (and (natp requests) (natp responses) (unsigned-byte-p 1 dispatch)
                (unsigned-byte-p 1 retire) (<= dispatch requests) (<= retire responses))
           (let ((next-responses (+ (- responses retire) dispatch))
                 (next-request-rank (- requests dispatch)))
             (and (natp next-request-rank)
                  (equal (+ next-responses next-request-rank) (- (+ requests responses) retire)))))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)
           :do-not-induct t))
  :rule-classes nil)
