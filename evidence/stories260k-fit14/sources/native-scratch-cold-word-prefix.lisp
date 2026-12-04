; Synchronize the word-memory definition list with the original plan's
; independently certified cold marks. The proof uses only true instruction
; stores and the original and fitted clocks, with no data assumptions.
(in-package "SV")

(include-book "native-scratch-cold-transaction" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s14-scratch-split-then-merge-row
 (implies (natp row) (equal (+ (* 128 (logtail 7 row)) (loghead 7 row)) row))
 :hints (("Goal" :use ((:instance bitops::logapp-of-logtail (bitops::x row) (bitops::n 7)))
    :in-theory (e/d (logapp ash) (bitops::logapp-of-logtail))))))

(local (defthmd s14-scratch-real-bank-kinds
 (implies (assoc-eq bank acl2::*s14-scratch-layout*) (not (member-eq bank '(:rom :tape :kc :vc))))
 :hints (("Goal" :in-theory (union-theories '(assoc-equal member-equal (:e car) (:e cdr) (:e equal) (:e consp) car-cons cdr-cons) (theory 'minimal-theory))))))

(local (defthmd s14-scratch-ordinary-flat-inverts-its-key
 (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp row))
   (equal (s14-flat-address (s14-scratch-m1-key bank row)) row))
 :hints (("Goal" :use (s14-scratch-real-bank-kinds)
  :in-theory (e/d (s14-flat-address s14-scratch-m1-key s14-scratch-two-index-bankp s14-scratch-split-then-merge-row member-equal nth)
  (loghead logtail s14-rom-offset acl2::tp-product)) :do-not-induct t))))

(local (defthmd s14-cold-recover-a-proper-address
 (implies (and (consp x) (true-listp x))
   (equal (append (butlast x 1) (list (car (last x)))) x))
 :hints (("Goal" :induct (len x) :in-theory (enable butlast take last)))))

(defthmd s14-cold-mark-on-a-proper-destination-adds-only-that-logical-address
 (implies (and (consp key) (true-listp key) (consp dst) (true-listp dst))
   (equal (acl2::s14-word-defined key (acl2::s14-mark-word dst marks))
     (or (acl2::s14-word-defined key marks) (equal key dst))))
 :hints (("Goal" :use ((:instance s14-cold-recover-a-proper-address (x key))
                       (:instance s14-cold-recover-a-proper-address (x dst)))
   :in-theory (e/d (acl2::s14-exact-definition-after-a-cold-shadow-store acl2::s14-cold-group acl2::s14-cold-bit)
      (butlast last binary-append acl2::s14-word-defined acl2::s14-mark-word)) :do-not-induct t)))

(local (defthmd s14-decoded-destination-is-really-a-proper-key
 (and (true-listp (acl2::s14-cold-decoded-destination s)) (consp (acl2::s14-cold-decoded-destination s)))
 :hints (("Goal" :in-theory (e/d (acl2::s14-cold-decoded-destination acl2::tp-address)
    (acl2::s14-cold-current-decode acl2::tp-indices))))))

(local (defthmd s14-ordinary-native-key-is-always-proper
 (and (consp (s14-scratch-m1-key bank probe)) (true-listp (s14-scratch-m1-key bank probe)) (equal (car (s14-scratch-m1-key bank probe)) bank))
 :hints (("Goal" :in-theory (enable s14-scratch-m1-key)))))

(defun s14-scratch-marker-implies-row-defined (bank probe marks defined)
 (or (not (acl2::s14-word-defined (s14-scratch-m1-key bank probe) marks)) (member-equal probe defined)))

(defthmd s14-cold-marks-and-native-initialized-rows-advance-together
 (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp probe) (acl2::s14-cold-latched-destination s)
               (s14-scratch-marker-implies-row-defined bank probe marks defined))
  (s14-scratch-marker-implies-row-defined bank probe (acl2::s14-cold-actual-instruction-markers marks rom s)
                                               (s14-scratch-defined-by-engine-clock bank defined rom s)))
 :hints (("Goal" :use ((:instance s14-cold-mark-on-a-proper-destination-adds-only-that-logical-address
    (key (s14-scratch-m1-key bank probe)) (dst (acl2::s14-cold-decoded-destination s)))
   (:instance s14-scratch-ordinary-flat-inverts-its-key (row probe)))
 :in-theory (union-theories '(acl2::s14-original-write-clock-marks-the-actual-transaction-destination
     acl2::s14-actual-issued-or-retained-transaction-has-its-decoded-m1-destination
  s14-decoded-destination-is-really-a-proper-key s14-ordinary-native-key-is-always-proper
  s14-scratch-marker-implies-row-defined s14-scratch-defined-by-engine-clock
  s14-scratch-defined-after s14-scratch-active-destination member-equal car-cons cdr-cons)
 (theory 'minimal-theory)) :do-not-induct t)))

(defun s14-scratch-live-pin-prefixp (rom s pins)
 (declare (xargs :measure (len pins)))
 (if (endp pins) t
   (b* (((mv next & &) (acl2::tp-engine rom s))) (and (consp (acl2::tp-get :plan s))
         (s14-scratch-live-pin-prefixp rom next (cdr pins))))))

(defun s14-scratch-simultaneous-prefix (bank physical rom s marks defined pins)
 (declare (xargs :measure (len pins)))
 (if (endp pins) (list physical s marks defined)
  (b* (((mv next & &) (acl2::tp-engine rom s))) (s14-scratch-simultaneous-prefix bank (s14-public-native-high physical 1 (car pins)) rom
    next (acl2::s14-cold-actual-instruction-markers marks rom s)
    (s14-scratch-defined-by-engine-clock bank defined rom s) (cdr pins)))))

(local (defthmd s14-scratch-length-of-nonempty-pin-prefix
 (implies (consp pins) (and (not (zp (len pins))) (equal (1- (len pins)) (len (cdr pins)))))
 :hints (("Goal" :in-theory (enable len)))))

(local (defthmd s14-scratch-empty-pin-prefix-has-length-zero
 (implies (not (consp pins)) (equal (len pins) 0)) :hints (("Goal" :in-theory (enable len)))))

(local (defthmd s14-scratch-simultaneous-prefix-matches-both-original-runners
 (let* ((joint (s14-scratch-simultaneous-prefix bank physical rom s marks defined pins))
        (physical-run (s14-scratch-run-genuine-engine bank physical rom s defined pins))
        (cold-run (acl2::s14-cold-original-prefix (len pins) rom s marks)))
  (implies (s14-scratch-live-pin-prefixp rom s pins)
    (and (equal (car joint) (car physical-run)) (equal (cadr joint) (cadr physical-run))
         (equal (cadr joint) (car cold-run)) (equal (caddr joint) (cadr cold-run))
         (equal (cadddr joint) (caddr physical-run)))))
 :hints (("Goal" :induct (s14-scratch-simultaneous-prefix bank physical rom s marks defined pins)
    :expand ((acl2::s14-cold-original-prefix (len pins) rom s marks) (acl2::s14-cold-original-prefix 0 rom s marks))
    :in-theory (union-theories '(s14-scratch-simultaneous-prefix s14-scratch-live-pin-prefixp s14-scratch-run-genuine-engine
      s14-scratch-length-of-nonempty-pin-prefix s14-scratch-empty-pin-prefix-has-length-zero (:e zp)
      car-cons cdr-cons endp) (theory 'minimal-theory))))))

(local (defthmd s14-scratch-simultaneous-prefix-tracks-every-original-marked-word
 (let ((j (s14-scratch-simultaneous-prefix bank physical rom s marks defined pins)))
 (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp probe) (acl2::s14-cold-latched-destination s)
    (s14-scratch-marker-implies-row-defined bank probe marks defined))
  (and (acl2::s14-cold-latched-destination (cadr j))
       (s14-scratch-marker-implies-row-defined bank probe (caddr j) (cadddr j)))))
 :hints (("Goal" :induct (s14-scratch-simultaneous-prefix bank physical rom s marks defined pins)
 :in-theory (union-theories '(s14-scratch-simultaneous-prefix s14-cold-marks-and-native-initialized-rows-advance-together
    acl2::s14-every-original-engine-clock-preserves-the-latched-m1-destination car-cons cdr-cons endp) (theory 'minimal-theory))))))

(defthmd s14-every-ordinary-m1-mark-from-a-genuine-engine-prefix-is-a-defined-native-word
 (let* ((nrun (s14-scratch-run-genuine-engine bank physical rom s nil pins))
        (mrun (acl2::s14-cold-original-prefix (len pins) rom s nil)) (marks (cadr mrun)))
  (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp probe) (zp (nfix (acl2::tp-get :age s)))
      (s14-scratch-live-pin-prefixp rom s pins)
      (acl2::s14-word-defined (s14-scratch-m1-key bank probe) marks))
    (and (equal (cadr nrun) (car mrun)) (member-equal probe (caddr nrun)))))
 :hints (("Goal" :use ((:instance s14-scratch-simultaneous-prefix-matches-both-original-runners (marks nil) (defined nil))
                       (:instance s14-scratch-simultaneous-prefix-tracks-every-original-marked-word (marks nil) (defined nil)))
 :in-theory (e/d (s14-scratch-marker-implies-row-defined acl2::s14-cold-latched-destination acl2::s14-word-defined acl2::tp-get)
  (s14-scratch-simultaneous-prefix acl2::s14-cold-original-prefix s14-scratch-run-genuine-engine s14-scratch-m1-key
   s14-scratch-live-pin-prefixp acl2::s14-cold-bit acl2::s14-cold-group acl2::s14-cold-decoded-destination))
  :do-not-induct t)))
