"""Current device reference for the renewable home-authorization protocol.

The original home_auth.py is hash-bound to recorded board runs. Reuse its
message, signature and reset logic, including its public demonstration key.
"""
from home_auth import BootDevice as _RecordedDevice, Reject


class BootDevice(_RecordedDevice):
    """Stop at the first deadline, including while a renewal is outstanding.

    The normal constructor takes durations in the units of its clock (seconds
    by default). Use for_cycles with an integer clock to model the RTL counters.
    """

    @classmethod
    def for_cycles(cls, home_public_key, *, clock, response_limit_cycles,
                   lease_cycles, **kwargs):
        # The first SEND interval is age zero. Both comparators close access
        # combinationally at N-1, before the edge that would count to N.
        if type(response_limit_cycles) is not int or type(lease_cycles) is not int:
            raise Reject("cycle limits must be integers")
        return cls(home_public_key, clock=clock, timeout=response_limit_cycles - 1,
                   lease=lease_cycles - 1, **kwargs)

    def _check_deadlines(self, pending, lease_until):
        now = self.clock()
        if ((pending and now >= self.started + self.timeout)
                or (lease_until is not None and now >= lease_until)):
            self.authorized = False
            self.failed = True

    def _expire(self):
        self._check_deadlines(self.request is not None, self.lease_until)

    def accept(self, grant):
        previous_limit = self.lease_until
        super().accept(grant)
        # The old lease and challenge must both survive signature verification.
        self._check_deadlines(True, previous_limit)
        if self.failed:
            raise Reject("authorization expired during verification")
