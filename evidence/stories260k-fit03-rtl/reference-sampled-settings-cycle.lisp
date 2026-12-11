(in-package "SV")
(include-book "reference-sampled-idle-pin-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(defund s03-reference-accepts-settings-p (sampled)
  (let ((partial (acl2::tp-get :partial sampled))
        (byte (nth 6 (acl2::tp-get :rx sampled))))
    (and (not (acl2::tp-get :tx sampled))
         (not (acl2::tp-get :plan sampled)) (not (acl2::tp-get :phase sampled))
         (not (acl2::tp-get :tape sampled))
         (true-listp partial) (equal (len partial) 19)
         (equal (cadr partial) 3) (equal (nth 2 partial) 2)
         (unsigned-byte-p 8 byte)
         (equal byte (acl2::tp-crc partial 0)))))

(local (defthmd s03-the-crc-byte-completes-the-reference-settings-frame
  (implies (and (equal (len partial) 19) (equal (cadr partial) 3)
                (unsigned-byte-p 8 byte))
    (equal (acl2::ts-parse byte partial wait)
           (mv (append partial (list byte)) nil 0)))
  :hints (("Goal" :in-theory (enable acl2::ts-parse unsigned-byte-p integer-range-p)))))

(local (defthmd s03-the-reference-settings-frame-retains-the-command-mode-and-crc
  (implies (and (true-listp partial) (equal (len partial) 19)
                (equal (cadr partial) 3) (equal (nth 2 partial) 2))
    (let ((frame (append partial (list byte))))
      (and (equal (cadr frame) 3)
           (equal (nth 2 frame) 2)
           (equal (take 19 frame) partial)
           (equal (nth 19 frame) byte))))
  :hints (("Goal"
           :use ((:instance acl2::nth-of-append (n 1) (x partial) (y (list byte)))
                 (:instance acl2::nth-of-append (n 2) (x partial) (y (list byte)))
                 (:instance acl2::nth-of-append (n 19) (x partial) (y (list byte))))
           :in-theory (e/d (acl2::take-of-append acl2::take-of-len-free)
                           (acl2::nth-of-append))))))

(local (defthmd s03-appending-a-crc-preserves-the-settings-payload-in-its-sixteen-byte-slice
  (implies (and (true-listp partial) (equal (len partial) 19))
    (equal (take 16 (nthcdr 3 (append partial (list byte))))
           (nthcdr 3 partial)))
  :hints (("Goal"
           :cases ((consp partial) (consp (cdr partial)) (consp (cddr partial)))
           :in-theory (enable nthcdr binary-append acl2::take-of-append acl2::take-of-len-free)))))

(defthmd s03-the-reference-settings-checksum-selects-the-seed-write-and-version-two-reply
  (b* ((partial (acl2::tp-get :partial sampled))
       (byte (nth 6 (acl2::tp-get :rx sampled)))
       ((mv packet & &) (acl2::ts-parse byte partial (acl2::tp-get :wait sampled))))
    (implies (s03-reference-accepts-settings-p sampled)
      (equal (s03-reference-packet-command-effects packet 0 0 0 0 winner)
             '(0 0 0 0 1 1 2 #x83))))
  :hints (("Goal"
           :use ((:instance s03-the-crc-byte-completes-the-reference-settings-frame
                            (partial (acl2::tp-get :partial sampled))
                            (byte (nth 6 (acl2::tp-get :rx sampled))) (wait (acl2::tp-get :wait sampled)))
                 (:instance s03-the-reference-settings-frame-retains-the-command-mode-and-crc
                            (partial (acl2::tp-get :partial sampled))
                            (byte (nth 6 (acl2::tp-get :rx sampled)))))
           :in-theory (union-theories '(s03-reference-accepts-settings-p s03-reference-packet-command-effects
                                        mv-nth car-cons cdr-cons (:e equal) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd s03-reference-settings-field-updates-preserve-each-unrelated-field
  (equal (acl2::tp-get field (acl2::tp-set key value sampled))
         (if (equal field key) value (acl2::tp-get field sampled)))
  :hints (("Goal" :induct (put-assoc-equal key value sampled)
           :in-theory (enable acl2::tp-get acl2::tp-set put-assoc-equal)))))

(defthmd s03-a-reference-settings-clock-installs-the-request-seed-and-replies-with-one-event
  (b* ((partial (acl2::tp-get :partial sampled))
       (seed (acl2::ts-seed-bytes (nthcdr 3 partial)))
       (rng (acl2::ts-initial seed))
       ((mv next effects commit) (acl2::ts-cycle pins edge rom sampled)))
    (implies (and (equal (car pins) 1) (s03-reference-accepts-settings-p sampled))
      (and (equal (acl2::tp-get :seed next) seed)
           (equal (acl2::tp-get :rng next) rng)
           (equal (acl2::tp-get :tx next) (list (acl2::tp-frame #x5a #x83 2) 0))
           (not (acl2::tp-get :partial next)) (equal (acl2::tp-get :wait next) 0)
           (equal (acl2::tp-get :tape next) (acl2::tp-get :tape sampled))
           (equal (acl2::tp-get :cached next) (acl2::tp-get :cached sampled))
           (equal (acl2::tp-get :ram next) (acl2::tp-get :ram sampled))
           (not (acl2::tp-get :plan next)) (not (acl2::tp-get :phase next))
           (equal effects (list (list :set-seed edge seed rng))) (not commit))))
  :hints (("Goal"
           :use ((:instance s03-the-crc-byte-completes-the-reference-settings-frame
                            (partial (acl2::tp-get :partial sampled))
                            (byte (nth 6 (acl2::tp-get :rx sampled))) (wait (acl2::tp-get :wait sampled)))
                 (:instance s03-the-reference-settings-frame-retains-the-command-mode-and-crc
                            (partial (acl2::tp-get :partial sampled))
                            (byte (nth 6 (acl2::tp-get :rx sampled))))
                 (:instance s03-appending-a-crc-preserves-the-settings-payload-in-its-sixteen-byte-slice
                            (partial (acl2::tp-get :partial sampled))
                            (byte (nth 6 (acl2::tp-get :rx sampled)))))
           :in-theory (union-theories '(s03-reference-accepts-settings-p acl2::ts-cycle acl2::ts-dispatch
                                        acl2::ts-update acl2::tp-reply s03-reference-settings-field-updates-preserve-each-unrelated-field
                                        mv-nth car-cons cdr-cons (:e binary-+) (:e equal) (:e eql) (:e endp)
                                        (:e eq) (:e zp) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
