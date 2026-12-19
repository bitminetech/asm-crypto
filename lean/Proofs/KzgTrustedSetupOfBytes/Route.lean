namespace Crypto.Kzg.TrustedSetupOfBytes

inductive Route where
  | invalid
  | accepted

def Route.toNat : Route → Nat
  | .invalid => 21
  | .accepted => 0

theorem Route.value (r : Route) : r.toNat = 0 ∨ r.toNat = 21 := by
  cases r <;> decide +kernel

#print axioms Route.value

end Crypto.Kzg.TrustedSetupOfBytes
