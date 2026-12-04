(in-package "SV")
(include-book "native-asserted-reset" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s14-reset-state-minimum (rx)
 (b* (((mv low &) (s14-native-minimum-half-clock nil 0 0 rx nil))
      ((mv high &) (s14-native-minimum-half-clock low 1 0 rx t)))
   high))

(defund s14-reset-state-actual (old rx)
 (b* (((mv next & &) (s14-native-observed-rise old (list 0 rx))))
   next))

(defthmd s14-qualified-reset-state-is-above-computed-minimum
 (svex-env-<<= (s14-reset-state-minimum rx) (s14-reset-state-actual old rx))
 :hints (("Goal"
          :use ((:instance s14-native-minimum-half-clock-is-sound
                    (lower nil) (prior old) (level 0) (rst 0) (postp nil))
                (:instance s14-native-minimum-half-clock-is-sound
                    (lower (mv-nth 0 (s14-native-minimum-half-clock nil 0 0 rx nil)))
                    (prior (mv-nth 0 (s14-native-half-clock old 0 0 rx nil)))
                    (level 1) (rst 0) (postp t)))
          :in-theory (union-theories '(s14-reset-state-minimum s14-reset-state-actual
                       s14-native-observed-rise s14-half-clock-has-pair-shape svex-env-<<=-empty
                       mv-nth (:e mv-nth) (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defun s14-native-state-slice (path width offset physical)
 (4vec-part-select offset width (svex-env-lookup (make-svar :name path :delay 1) physical)))

(defun s14-select-native-state (fields physical)
 (if (endp fields) nil
  (let ((field (car fields)))
   (cons (s14-native-state-slice (car field) (cadr field) (nfix (caddr field)) physical)
         (s14-select-native-state (cdr fields) physical)))))

(defconst *s14-reset-receiver-registers*
 '((("rx" . "state_q") 2) (("rx" . "counter_q") 8) (("rx" . "bit_q") 3) (("rx" . "shift_q") 8)
   (("rx" . "serial_meta_q") 1) (("rx" . "serial_sync_q") 1) ("rx_valid" 1) ("rx_byte" 8)))
(defconst *s14-reset-parser-registers*
 '(("rx_index" 3) ("opcode" 8) ("low_byte" 8) ("high_byte" 8) ("checksum" 8)))
(defconst *s14-reset-service-registers*
 '(("busy_Z" 1) ("sending" 1) ("length" 8) ("cached" 8)
   ("tx_index" 3)
   ("response_kind" 1 7) ("response_kind" 1 6) ("response_kind" 1 3)
   ("response_kind" 1 1) ("response_kind" 1 0)
   ("response_low" 8) ("response_high" 1) ("response_crc" 8)))
(defconst *s14-reset-serializer-registers*
 '((("tx" . "counter_q") 8) (("tx" . "bit_q") 4) (("tx" . "shift_q") 9) ("busy_q" 1)))
(defconst *s14-reset-public-physical-words*
 (append *s14-reset-receiver-registers* *s14-reset-parser-registers*
         *s14-reset-service-registers* *s14-reset-serializer-registers*))

(defun s14-reset-field-keys (fields)
 (if (endp fields) nil
  (cons (make-svar :name (caar fields) :delay 1) (s14-reset-field-keys (cdr fields)))))
(assert-event (subsetp-equal (s14-reset-field-keys *s14-reset-public-physical-words*)
                            (acl2::alist-keys (car (s14-machine-tables)))))

(defconst *s14-public-reset-words*
 '(0 0 0 0 1 1 0 0   0 0 0 0 0   0 0 0 0 0 0 0 0 0 0 0 0 0   0 0 511 0))

(defthmd s14-computed-native-reset-state-has-the-startup-words
 (implies (bitp rx)
   (equal (s14-select-native-state *s14-reset-public-physical-words* (s14-reset-state-minimum rx))
          *s14-public-reset-words*))
 :hints (("Goal" :in-theory (union-theories '(bitp (:e s14-select-native-state) (:e s14-reset-state-minimum))
                               (theory 'minimal-theory)))))

(local (defthm s14-two-valued-vector-is-fixed-by-refinement
 (implies (and (integerp known) (4vec-p real) (4vec-<<= known real))
          (equal real known))
 :rule-classes nil
 :hints (("Goal" :use ((:instance 4vec-<<=-2vec (n known) (n1 real)))
          :in-theory (e/d (2vec-p 4vec-equiv 4vec-fix 4vec->upper 4vec->lower) (4vec-<<=-2vec))))))

(defthmd s14-known-native-state-slices-survive-refinement
 (let ((known (s14-native-state-slice path width offset lower))
       (observed (s14-native-state-slice path width offset actual)))
   (implies (and (svex-env-<<= lower actual) (integerp known))
            (equal observed known)))
 :hints (("Goal"
          :use ((:instance svex-env-<<=-necc
                    (x lower) (y actual) (var (make-svar :name path :delay 1)))
                (:instance 4vec-part-select-monotonic
                    (lsb offset) (lsb1 offset) (width1 width)
                    (in (svex-env-lookup (make-svar :name path :delay 1) lower))
                    (in1 (svex-env-lookup (make-svar :name path :delay 1) actual)))
                (:instance s14-two-valued-vector-is-fixed-by-refinement
                    (known (4vec-part-select offset width (svex-env-lookup (make-svar :name path :delay 1) lower)))
                    (real (4vec-part-select offset width (svex-env-lookup (make-svar :name path :delay 1) actual)))))
          :in-theory (e/d (s14-native-state-slice 4vec-<<=-2vec 2vec-p 4vec-equiv 4vec-<<=-self)
                            (svex-env-<<=-necc 4vec-part-select 4vec-part-select-monotonic)))))

(defthmd s14-known-native-state-vector-survives-refinement
 (implies (and (svex-env-<<= lower actual)
               (integer-listp (s14-select-native-state fields lower)))
          (equal (s14-select-native-state fields actual) (s14-select-native-state fields lower)))
 :hints (("Goal" :induct (s14-select-native-state fields actual)
          :in-theory (union-theories '(s14-select-native-state integer-listp endp car-cons
                         cdr-cons) (theory 'minimal-theory)))
          ("Subgoal *1/2" :use ((:instance s14-known-native-state-slices-survive-refinement
                     (path (caar fields)) (width (cadar fields)) (offset (nfix (caddar fields))))))))


(defthm s14-fitted-receiver-parser-and-transmitter-start-in-reset-state
 (implies (bitp rx)
   (equal (s14-select-native-state *s14-reset-public-physical-words* (s14-reset-state-actual old rx))
          *s14-public-reset-words*))
 :hints (("Goal" :use (s14-qualified-reset-state-is-above-computed-minimum
                       s14-computed-native-reset-state-has-the-startup-words
                       (:instance s14-known-native-state-vector-survives-refinement
                          (fields *s14-reset-public-physical-words*)
                          (lower (s14-reset-state-minimum rx))
                          (actual (s14-reset-state-actual old rx))))
          :in-theory (union-theories '((:e integer-listp)) (theory 'minimal-theory)))))
