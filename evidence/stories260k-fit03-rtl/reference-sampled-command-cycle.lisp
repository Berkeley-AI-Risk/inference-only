(in-package "SV")
(include-book "source-packet-reference-commands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-active-dispatch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/len" :dir :system))

(local (defthmd s03-reading-a-reference-field-after-an-update
  (equal (acl2::tp-get field (acl2::tp-set key value sampled))
         (if (equal key field) value (acl2::tp-get field sampled)))
  :hints (("Goal"
           :induct (put-assoc-equal key value sampled)
           :in-theory (enable acl2::tp-get acl2::tp-set put-assoc-equal)))))

(local (defthmd s03-creating-a-reference-reply-installs-its-exact-five-byte-frame
  (equal (acl2::tp-get :tx (acl2::tp-reply kind token sampled))
         (list (acl2::tp-frame #x5a kind token) 0))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::tp-reply s03-reading-a-reference-field-after-an-update
                                        (:e equal))
                                      (theory 'minimal-theory))))))

(defund s03-reference-command-reply (effects)
  (and (equal (nth 5 effects) 1)
       (list (acl2::tp-frame #x5a (nth 7 effects) (nth 6 effects)) 0)))

(defund s03-reference-idle-command-events (packet edge sampled effects)
  (let* ((tape (acl2::tp-get :tape sampled))
         (seed (acl2::ts-seed-bytes (take 16 (nthcdr 3 packet)))))
    (cond ((equal (nth 1 effects) 1)
           (list (list :invalidate edge) (list :rewind edge (acl2::ts-initial (acl2::tp-get :seed sampled)))))
          ((equal (nth 2 effects) 1)
           (list (list :write edge (list :tape (len tape)) (acl2::tp-token packet))))
          ((equal (nth 4 effects) 1)
           (list (list :set-seed edge seed (acl2::ts-initial seed))))
          (t nil))))

(local (defthmd s03-a-complete-reference-packet-with-a-byte-opcode-has-a-classified-kind
  (implies (and packet (unsigned-byte-p 8 (cadr packet)))
    (member-equal (acl2::tp-kind packet) '(0 1 2 :malformed)))
  :hints (("Goal"
           :in-theory (e/d (acl2::tp-kind unsigned-byte-p integer-range-p)
                           (acl2::tp-crc))))))

(defthmd s03-the-idle-reference-dispatch-reply-and-effects-are-the-packet-control-actions
  (b* ((tape (acl2::tp-get :tape sampled))
       (actions (s03-reference-packet-command-effects packet (len tape) 0 0 0 0))
       ((mv next effects commit) (acl2::ts-dispatch rom packet edge sampled)))
    (implies (and (true-listp tape) (not (acl2::tp-get :tx sampled))
                  (implies (and packet (not (eq packet :timeout)))
                    (unsigned-byte-p 8 (cadr packet)))
                  (not (acl2::tp-get :plan sampled)) (not (acl2::tp-get :phase sampled)))
      (and (equal (acl2::tp-get :tx next) (s03-reference-command-reply actions))
           (equal effects (s03-reference-idle-command-events packet edge sampled actions))
           (equal commit nil))))
  :hints (("Goal"
           :use s03-a-complete-reference-packet-with-a-byte-opcode-has-a-classified-kind
           :in-theory (e/d (acl2::ts-dispatch acl2::tp-dispatch acl2::ts-update (:e binary-logior)
                            s03-reference-packet-command-effects s03-reference-command-reply
                            s03-reference-idle-command-events s03-reading-a-reference-field-after-an-update
                            s03-creating-a-reference-reply-installs-its-exact-five-byte-frame
                            nth car-cons cdr-cons len acl2::len-when-atom)
                           (acl2::tp-get acl2::tp-set acl2::tp-kind acl2::tp-token
                            acl2::tp-reply acl2::ts-core-plan acl2::tp-frame
                            acl2::ts-core-clock acl2::ts-sample-clock acl2::tp-engine
                            acl2::ts-initial acl2::ts-seed-bytes acl2::tp-crc logior))
           :do-not-induct t)))
