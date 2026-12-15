import Proofs.Secp256k1LiftX.Storage
import Proofs.Secp256k1LiftX.ARMInvocation

namespace Crypto.Secp256k1.LiftX.ARM64

open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)

def storage (base : BitVec 64) (s : Arm64.State) : Storage :=
  ⟨work s,nestedStack s,savedArea s,stackBuffer s,modulusTable base,sevenTable base,exponentTable base⟩

theorem Invocation.storage_valid {base : BitVec 64} {s : Arm64.State} (c : Invocation base s) :
    (storage base s).Valid := by
  have st := c.stackRead.valid
  exact ⟨c.work_valid,c.table.valid,c.seven.valid,c.exponent.valid,rfl,rfl,rfl,
    regionSlice_inside _ 0 192 st (by change 192 ≤ 480; decide),
    regionSlice_inside _ 192 192 st (by change 192 + 192 ≤ 480; decide),
    regionSlice_inside _ 384 96 st (by exact Nat.le_refl 480),
    c.nested_locals,regionSlices_disjoint _ 0 192 384 96 st (by decide) (by exact Nat.le_refl 480),
    c.locals_saved,c.stackOutput,c.stackTable,c.stackSeven,c.stackExponent,c.outputTable,c.outputSeven,c.outputExponent⟩

end Crypto.Secp256k1.LiftX.ARM64
