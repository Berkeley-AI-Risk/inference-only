(in-package "SV")
(include-book "fixed-storage" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun s14-held-planes (w count old)
 (if (zp count) 0 (logapp w old (s14-held-planes w (1- count) (logtail w old)))))
(defthmd s14-prom-idle-word
 (implies (and (s14-prom-addressp w i) (integerp memory))
  (equal (logapp w (s14-prom-clock w 0 (s14-prom-data w i memory) (loghead w old)) rest)
         (logapp w old rest)))
 :hints (("Goal" :use ((:instance s14-prom-idle-plane)
                      (:instance s14-prom-low-congruence (z rest) (y old)
                       (x (s14-prom-clock w 0 (s14-prom-data w i memory) (loghead w old)))))
          :in-theory (theory 'minimal-theory))))
(defthmd s14-held-port-bundle
 (implies (and (s14-prom-addressp w i) (integer-listp images))
   (equal (s14-prom-plane-edge w i images 0 old) (s14-held-planes w (len images) old)))
 :hints (("Goal" :induct (s14-prom-plane-edge w i images 0 old)
         :in-theory (e/d (s14-prom-idle-word) (s14-prom-clock s14-prom-data s14-prom-addressp logapp)))))
(fgl::def-fgl-thm s14-held-ten-bits
 (implies (unsigned-byte-p 10 x) (equal (s14-held-planes 1 10 x) x)) :rule-classes nil)
(fgl::def-fgl-thm s14-held-one-halfword
 (implies (unsigned-byte-p 16 x) (equal (s14-held-planes 16 1 x) x)) :rule-classes nil)

(defun s14-ten-planes-p (banks)
 (if (atom banks) (null banks) (and (equal (len (car banks)) 10) (s14-ten-planes-p (cdr banks)))))
(defthmd s14-nth-ten-planes
 (implies (and (s14-ten-planes-p banks) (natp n) (< n (len banks)))
          (equal (len (nth n banks)) 10))
 :hints (("Goal" :induct (nth n banks))))
(assert-event (and (s14-ten-planes-p *s14-native-w10*) (equal (len *s14-native-w10*) 16)
                   (equal (len *s14-native-rotary*) 1)))
(defthmd s14-fitted-idle-w10-plane-bundle
 (implies (and (unsigned-byte-p 4 bank) (unsigned-byte-p 14 offset) (unsigned-byte-p 10 old))
     (equal (s14-prom-plane-edge 1 offset (nth bank *s14-native-w10*) 0 old) old))
 :hints (("Goal" :use ((:instance s14-held-port-bundle (w 1) (i offset)
                                 (images (nth bank *s14-native-w10*)))
                       (:instance s14-nth-int-planes (i bank) (banks *s14-native-w10*))
                       (:instance s14-nth-ten-planes (n bank) (banks *s14-native-w10*))
                       (:instance s14-held-ten-bits (x old)))
          :in-theory (e/d (s14-prom-addressp unsigned-byte-p integer-range-p)
                      (s14-prom-plane-edge s14-held-planes (:definition s14-ten-planes-p))))))
(defthmd s14-fitted-idle-rotary-cell
 (implies (and (unsigned-byte-p 10 addr) (unsigned-byte-p 16 old))
   (equal (s14-prom-plane-edge 16 addr *s14-native-rotary* 0 old) old))
 :hints (("Goal" :use ((:instance s14-held-port-bundle (w 16) (i addr) (images *s14-native-rotary*))
                       (:instance s14-held-one-halfword (x old)))
             :in-theory (disable s14-held-planes s14-prom-plane-edge))))
(defun s14-native-bank-word (bank address mask old)
 (s14-prom-plane-edge 1 (loghead 14 address) (nth bank *s14-native-w10*) (logbit bank mask) old))
(fgl::def-fgl-thm s14-one-hot-projection
 (implies (and (unsigned-byte-p 4 bank) (unsigned-byte-p 18 addr))
   (equal (logbit bank (ash 1 (logtail 14 addr))) (if (equal bank (logtail 14 addr)) 1 0)))
 :rule-classes :rewrite)
(fgl::def-fgl-thm s14-weight-bank-bounds
 (implies (unsigned-byte-p 18 a) (and (unsigned-byte-p 4 (logtail 14 a)) (<= 0 (logtail 14 a))))
 :rule-classes nil)
(fgl::def-fgl-thm s14-zero-enable-mask
 (implies (unsigned-byte-p 4 bank) (equal (logbit bank 0) 0)) :rule-classes :rewrite)
(defthm s14-each-w10-physical-bank-takes-one-authorized-edge
 (implies (and (unsigned-byte-p 4 bank) (unsigned-byte-p 18 address) (< address 260032)
               (unsigned-byte-p 10 old) (bitp request))
   (let ((mask (if (equal request 1) (ash 1 (logtail 14 address)) 0)))
    (equal (logext 10 (s14-native-bank-word bank address mask old))
           (if (and (equal request 1) (equal bank (logtail 14 address)))
               (nth address (s14-fixed-weight-words)) (logext 10 old)))))
 :hints (("Goal" :cases ((equal request 1) (equal bank (logtail 14 address)))
           :use ((:instance s14-weight-bank-bounds (a address)) (:instance s14-fitted-w10-and-rotary-enabled-ports-deliver-m2 (wa address) (ra 0)))
           :in-theory (e/d (s14-native-bank-word s14-one-hot-projection s14-fitted-idle-w10-plane-bundle bitp)
                       (s14-prom-plane-edge s14-fixed-weight-words s14-fixed-rotary-words
                        (:e s14-fixed-weight-words) (:e s14-fixed-rotary-words)))))
 :rule-classes nil)

(defun s14-model-post-banks (count bank address mask payload)
 (if (zp count) 0
    (let ((old (loghead 10 (logtail (* 10 bank) payload))))
     (logapp 10 (s14-native-bank-word bank address mask old)
              (s14-model-post-banks (1- count) (1+ (nfix bank)) address mask payload)))))
(defun s14-model-bank-ind (n k bank)
 (if (or (zp n) (zp k)) (list n k bank)
     (s14-model-bank-ind (1- n) (1- k) (1+ (nfix bank)))))
(defthmd s14-post-return-bank
 (implies (and (natp bank) (natp count) (natp k) (< k count))
  (equal (loghead 10 (logtail (* 10 k) (s14-model-post-banks count bank address mask payload)))
   (loghead 10 (s14-native-bank-word (+ bank k) address mask
                    (loghead 10 (logtail (* 10 (+ bank k)) payload))))))
 :hints (("Goal" :induct (s14-model-bank-ind count k bank) :expand ((s14-model-post-banks count bank address mask payload))
           :in-theory (e/d (bitops::logtail-of-logapp-split) (s14-native-bank-word)))))
(defthmd s14-post-banks-width
 (implies (natp n) (unsigned-byte-p (* 10 n) (s14-model-post-banks n bank address mask payload)))
 :hints (("Goal" :induct (s14-model-post-banks n bank address mask payload)
           :in-theory (enable bitops::unsigned-byte-p-of-logapp))))
(defthmd s14-physical-return-mux
 (implies (and (unsigned-byte-p 4 saved) (unsigned-byte-p 160 payload))
   (equal (nth 4 (s14-immutable-native-pins 0 0 0 0 1 1 0 saved payload))
          (loghead 10 (logtail (* 10 saved) payload))))
 :hints (("Goal" :use ((:instance s14-fitted-immutable-bank-enables-and-return-mux
                (pc 0) (age 0) (busy 0) (fault 0) (reset 1) (permit 1) (address 0)))
                 :in-theory (disable s14-immutable-native-pins))))
(defun s14-native-w10-return (address req mask saved payload)
 (let* ((captured-bank (s14-word-next 4 req (logtail 14 address) saved))
        (post (s14-model-post-banks 16 0 address mask payload)))
   (logext 10 (nth 4 (s14-immutable-native-pins 0 0 0 0 1 1 0 captured-bank post)))))
(defthmd s14-equal-signed-from-low
 (implies (equal (loghead 10 x) (loghead 10 y))
          (equal (logext 10 x) (logext 10 y)))
 :hints (("Goal" :use ((:instance bitops::cancel-loghead-under-logext (m 10) (n 10))
                       (:instance bitops::cancel-loghead-under-logext (m 10) (n 10) (x y)))
            :in-theory (disable bitops::cancel-loghead-under-logext))))
(defthmd s14-post-signed-bank
 (implies (and (natp bank) (natp count) (natp k) (< k count))
  (equal (logext 10 (logtail (* 10 k) (s14-model-post-banks count bank address mask payload)))
       (logext 10 (s14-native-bank-word (+ bank k) address mask
                    (loghead 10 (logtail (* 10 (+ bank k)) payload))))))
 :hints (("Goal" :use ((:instance s14-post-return-bank)
            (:instance s14-equal-signed-from-low
               (x (logtail (* 10 k) (s14-model-post-banks count bank address mask payload)))
               (y (s14-native-bank-word (+ bank k) address mask
                    (loghead 10 (logtail (* 10 (+ bank k)) payload))))))
           :in-theory (theory 'minimal-theory))))
(fgl::def-fgl-thm s14-weight-bank-under-sixteen
 (implies (unsigned-byte-p 18 a) (< (logtail 14 a) 16)) :rule-classes nil)
(defthm s14-native-w10-read-to-visible-weight
 (implies (and (unsigned-byte-p 18 address) (< address 260032) (bitp req)
               (unsigned-byte-p 4 saved) (unsigned-byte-p 160 payload))
   (let ((mask (if (equal req 1) (ash 1 (logtail 14 address)) 0)))
    (equal (s14-native-w10-return address req mask saved payload)
           (if (equal req 1) (nth address (s14-fixed-weight-words))
             (logext 10 (logtail (* 10 saved) payload))))))
 :hints (("Goal" :cases ((equal req 1))
           :use ((:instance s14-weight-bank-under-sixteen (a address)) (:instance s14-weight-bank-bounds (a address))
                 (:instance s14-post-signed-bank (bank 0) (count 16)
                   (k (if (equal req 1) (logtail 14 address) saved))
                   (mask (if (equal req 1) (ash 1 (logtail 14 address)) 0)))
                 (:instance s14-post-banks-width (n 16) (bank 0)
                    (mask (if (equal req 1) (ash 1 (logtail 14 address)) 0)))
                 (:instance s14-each-w10-physical-bank-takes-one-authorized-edge
                   (bank (if (equal req 1) (logtail 14 address) saved)) (request req)
                   (old (loghead 10 (logtail (* 10 (if (equal req 1) (logtail 14 address) saved)) payload)))))
           :in-theory (e/d (s14-physical-return-mux s14-post-return-bank s14-post-signed-bank s14-native-w10-return
                            s14-word-capture bitp)
                        (s14-immutable-native-pins s14-model-post-banks s14-word-next s14-native-bank-word
                         s14-fixed-weight-words (:e s14-fixed-weight-words)))))
 :rule-classes nil)

(defun s14-w10-request-p (pc age busy fault reset permit)
 (and (equal busy 1) (equal fault 0) (equal reset 1) (equal permit 1)
      (or (and (equal age 0) (member-equal pc *s14-weight-sites*))
          (and (equal age 1) (member-equal pc *s14-embed-sites*)))))
(defthm s14-native-schedule-to-visible-trained-weight
 (implies (and (unsigned-byte-p 8 pc) (< pc 104) (unsigned-byte-p 7 age) (bitp busy)
               (bitp fault) (bitp reset) (bitp permit) (unsigned-byte-p 18 address) (< address 260032)
               (unsigned-byte-p 4 saved) (unsigned-byte-p 160 payload))
   (let ((pins (s14-immutable-native-pins pc age busy fault reset permit address saved payload)))
    (equal (s14-native-w10-return address (nth 0 pins) (nth 3 pins) saved payload)
           (if (s14-w10-request-p pc age busy fault reset permit)
               (nth address (s14-fixed-weight-words)) (logext 10 (logtail (* 10 saved) payload))))))
 :hints (("Goal" :use ((:instance s14-fitted-immutable-bank-enables-and-return-mux)
                       (:instance s14-native-w10-read-to-visible-weight
                               (req (if (s14-w10-request-p pc age busy fault reset permit) 1 0))))
          :in-theory (e/d (s14-w10-request-p)
                          (s14-immutable-native-pins s14-native-w10-return s14-fixed-weight-words
                           (:e s14-fixed-weight-words)))))
 :rule-classes nil)
(defthm s14-fitted-rotary-native-word-or-hold
 (implies (and (bitp req) (unsigned-byte-p 10 addr) (unsigned-byte-p 16 old))
  (equal (logext 16 (s14-prom-plane-edge 16 addr *s14-native-rotary* req old))
         (if (equal req 1) (nth addr (s14-fixed-rotary-words)) (logext 16 old))))
 :hints (("Goal" :use ((:instance s14-fitted-w10-and-rotary-enabled-ports-deliver-m2 (wa 0) (ra addr)))
           :cases ((equal req 1))
           :in-theory (e/d (bitp s14-fitted-idle-rotary-cell)
                          (s14-prom-plane-edge s14-fixed-weight-words s14-fixed-rotary-words
                           (:e s14-fixed-rotary-words) (:e s14-fixed-weight-words)))))
 :rule-classes nil)
