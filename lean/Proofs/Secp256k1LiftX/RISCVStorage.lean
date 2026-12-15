import Proofs.Secp256k1LiftX.Storage
import Proofs.Secp256k1LiftX.RISCVInvocation

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)

def storage (base : BitVec 64) (s : Crypto.RISCV64.CPU) : Storage :=
  ⟨work s,nestedStack s,savedArea s,stackBuffer s,modulusTable base,sevenTable base,exponentTable base⟩

theorem Invocation.storage_valid {base : Crypto.RISCV64.Addr} {s : Crypto.RISCV64.CPU} (c : Invocation base s) :
    (storage base s).Valid := by
  have st := c.stackRead.extent
  exact ⟨c.work_valid,c.table.extent,c.seven.extent,c.exp.extent,rfl,rfl,rfl,
    regionSlice_inside _ 0 240 st (by change 240 ≤ 544; decide),
    regionSlice_inside _ 240 192 st (by change 240 + 192 ≤ 544; decide),
    regionSlice_inside _ 432 112 st (by exact Nat.le_refl 544),
    c.nested_locals,regionSlices_disjoint _ 0 240 432 112 st (by decide) (by exact Nat.le_refl 544),
    c.locals_saved,c.stackOutput,c.stackTable,c.stackSeven,c.stackExponent,c.outputTable,c.outputSeven,c.outputExponent⟩

end Crypto.Secp256k1.LiftX.RISCV64
