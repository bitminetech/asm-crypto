import Proofs.Secp256k1LiftX.Storage
import Proofs.Secp256k1LiftX.X86Invocation

namespace Crypto.Secp256k1.LiftX.X86_64

open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)

def storage (base : BitVec 64) (s : X86.Cpu) : Storage :=
  ⟨work s,nestedStack s,savedArea s,stackBuffer s,modulusTable base,sevenTable base,exponentTable base⟩

theorem Invocation.storage_valid {base : X86.Val} {a : Crypto.Baseline.Authority} {s : X86.Cpu} (c : Invocation base a s) :
    (storage base s).Valid := by
  have st := c.stackRead.extent
  exact ⟨c.work_valid,c.table.extent,c.seven.extent,c.exp.extent,rfl,rfl,rfl,
    regionSlice_inside _ 0 216 st (by change 216 ≤ 464; decide),
    regionSlice_inside _ 216 192 st (by change 216 + 192 ≤ 464; decide),
    regionSlice_inside _ 416 48 st (by exact Nat.le_refl 464),
    c.nested_locals,regionSlices_disjoint _ 0 216 416 48 st (by decide) (by exact Nat.le_refl 464),
    c.locals_saved,c.stackOutput,c.stackTable,c.stackSeven,c.stackExponent,c.outputTable,c.outputSeven,c.outputExponent⟩

end Crypto.Secp256k1.LiftX.X86_64
