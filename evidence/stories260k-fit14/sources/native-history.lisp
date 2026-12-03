(in-package "SV")
(include-book "native-machine" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "payload-observer" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s14-physical-record (pre post edge ghost)
 (with-fast-alist pre (with-fast-alist post
   (s14-observe-verified-board-edge pre post edge ghost))))

(defun s14-physical-history (samples registers ghost edge)
 (if (endp samples) nil
   (b* (((mv next pre post) (s14-native-observed-rise registers (car samples)))
        ((mv record ghost) (s14-physical-record pre post edge ghost)))
     (cons record (s14-physical-history (cdr samples) next ghost (1+ edge))))))

; Pin zero is the sampled, qualified service reset. The physical board boundary
; theorem covers the button/lock synchronizers and falling-edge qualification.
(defun acl2::stories260k-board-run-from-reset (powerup history)
 (s14-physical-history (cons '(0 1) history) (s14-native-cold powerup) nil 0))

(local (defthm s14-physical-len-cons
 (equal (len (cons a l)) (+ 1 (len l)))
 :hints (("Goal" :in-theory (enable len)))))

(defthm s14-physical-history-record-count
 (equal (len (s14-physical-history samples registers ghost edge)) (len samples))
 :hints (("Goal" :induct (s14-physical-history samples registers ghost edge)
          :in-theory (union-theories '(s14-physical-history s14-physical-len-cons endp len cdr-cons car-cons) (theory 'minimal-theory)))))

(defthm s14-native-board-run-records-every-sampled-edge
 (equal (len (acl2::stories260k-board-run-from-reset powerup history)) (+ 1 (len history)))
 :hints (("Goal" :in-theory (union-theories '(acl2::stories260k-board-run-from-reset
              s14-physical-history-record-count s14-physical-len-cons) (theory 'minimal-theory)))))
