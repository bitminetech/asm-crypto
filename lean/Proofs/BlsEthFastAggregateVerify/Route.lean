namespace Crypto.BlsEthFastAggregateVerify

/-- Each of the three exits has a distinct linked epilogue. -/
inductive Route where
  | insufficient
  | worker
  | empty

def Route.toNat : Route → Nat
  | .insufficient => 1
  | .worker | .empty => 0

end Crypto.BlsEthFastAggregateVerify
