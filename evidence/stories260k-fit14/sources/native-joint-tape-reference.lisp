(in-package "SV")
(include-book "routed-command-cycle" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "std/lists/append" :dir :system))

(defthmd s14-original-length-and-cache-follow-clear-append-and-commit
  (let* ((phase (acl2::m5ds-phase pins ref))
         (next (acl2::m5ds-next pins edge rom ref))
         (len (len (acl2::tp-get :tape ref)))
         (cached (nfix (acl2::tp-get :cached ref)))
         (clear (member-equal phase '(:reset :clear)))
         (commit (m5ds-source-commit pins rom ref)))
    (and (equal (len (acl2::tp-get :tape next))
                (cond (clear 0) ((or (equal phase :append) commit) (1+ len)) (t len)))
         (equal (nfix (acl2::tp-get :cached next))
                (cond (clear 0) (commit len) (t cached)))))
  :hints (("Goal"
    :cases ((member-equal (acl2::m5ds-phase pins ref) '(:reset :clear))
            (equal (acl2::m5ds-phase pins ref) :run)
            (equal (acl2::m5ds-phase pins ref) :launch))
    :use ((:instance acl2::m5ds-reference-append-and-running-commit-are-the-only-new-tape-words
            (acl2::pins pins) (acl2::s ref) (acl2::edge edge) (acl2::rom rom))
          (:instance acl2::m5ds-original-parked-cycle-retains-or-invalidates-its-architectural-state
            (acl2::pins pins) (acl2::s ref) (acl2::edge edge) (acl2::rom rom))
          (:instance acl2::m5ds-launch-next-has-the-exact-new-model-cursor-and-storage
            (acl2::pins pins) (acl2::s ref) (acl2::edge edge) (acl2::rom rom))
          (:instance acl2::m5ds-original-cycle-on-a-running-clock-is-precisely-the-prepared-engine
            (acl2::pins pins) (acl2::s ref) (acl2::edge edge) (acl2::rom rom))
          (:instance acl2::m5ds-reference-running-post-tape-cache-and-serial-owner
            (acl2::s (acl2::m5ds-serial-prepared (cadr pins) ref)) (acl2::rom rom))
          (:instance acl2::m5ds-serial-preparation-preserves-original-engine-registers
            (acl2::k :cached) (acl2::s ref) (acl2::rx (cadr pins)))
          (:instance acl2::m5ds-serial-preparation-preserves-original-engine-registers
            (acl2::k :tape) (acl2::s ref) (acl2::rx (cadr pins))))
    :in-theory (union-theories '(m5ds-source-commit acl2::len-of-append
           len (:type-prescription len) acl2::unicity-of-0 acl2::commutativity-of-+
           nfix member-equal member-eq (:e binary-+)
           (:e car) (:e cdr) (:e equal) (:e len) (:e nfix) car-cons cdr-cons)
          (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
