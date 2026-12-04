(in-package "SV")
(include-book "observer-core-enables" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "tape-port" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(defun s14-public-tape-enable-pair (pins)
 (logapp 1 (nth 1 pins) (nth 0 pins)))
(defun s14-all-native-storage-row-strobes
 (idx op lo hi crc valid byte rst sending busy fault pc age i length winner ell j pos weight arg other)
 (let ((tape (s14-tape-native-pins idx op lo hi crc valid byte rst sending busy fault pc age i length winner)))
   (logapp 92 (s14-core-word-row-enables pc age ell i j pos weight arg other busy fault rst (nth 3 tape))
           (s14-public-tape-enable-pair tape))))
(defun s14-architectural-storage-row-strobes
 (idx op lo hi crc valid byte rst sending busy fault pc age i length winner ell weight arg)
 (let ((tape (s14-tape-public-control idx op lo hi crc valid byte rst sending busy fault pc age i length winner)))
   (logapp 92 (if (and (eql busy 1) (eql fault 0) (eql rst 1) (eql (nth 3 tape) 1))
              (s14-expected-word-row-enable-pairs acl2::*s14-core-lane-enable-families*
                                 (nth pc *s14-pc-insns*) age ell weight arg) 0)
           (s14-public-tape-enable-pair tape))))
(local (defthm s14-decoded-service-clear-produces-one-permit-bit
 (bitp (nth 3 (s14-tape-public-control idx op lo hi crc valid byte rst sending busy fault pc age i length winner)))
 :hints (("Goal" :in-theory (enable s14-tape-public-control bitp)))))
(defthmd s14-all-94-physical-storage-read-write-strobes-under-the-real-public-service
 (implies (and (s14-tape-public-domain) (unsigned-byte-p 3 ell) (< ell 5)
               (unsigned-byte-p 8 j) (unsigned-byte-p 7 pos) (unsigned-byte-p 18 weight)
               (unsigned-byte-p 64 arg) (unsigned-byte-p 549 other)
               (implies (member-equal pc '(38 39)) (< i 32))
               (implies (member-equal pc '(43 51)) (and (< i 8) (<= j pos))))
  (equal (s14-all-native-storage-row-strobes idx op lo hi crc valid byte rst sending busy fault pc age i length winner
                                            ell j pos weight arg other)
         (s14-architectural-storage-row-strobes idx op lo hi crc valid byte rst sending busy fault pc age i length winner
                                               ell weight arg)))
 :hints (("Goal" :use (s14-fitted-tape-command-and-finish-pins
                        (:instance s14-all-92-native-core-word-port-strobes-refine-every-m1-instruction
                           (permit (nth 3 (s14-tape-public-control idx op lo hi crc valid byte rst sending busy fault
                                                                  pc age i length winner)))))
    :in-theory (e/d (s14-all-native-storage-row-strobes s14-architectural-storage-row-strobes
                     s14-complete-core-lane-enables-refine s14-live-lane-domain)
                    (s14-tape-native-pins s14-tape-public-control s14-core-word-row-enables
                     s14-expected-word-row-enable-pairs s14-public-tape-enable-pair nth)))))
