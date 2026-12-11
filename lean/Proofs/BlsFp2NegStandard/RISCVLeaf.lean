import Proofs.BlsFpNeg.RISCV64StandardSailImage

namespace Crypto.BlsFp2NegStandard.RISCV64.Coefficient

open Crypto.BlsFpNeg.RISCV64.Standard.Actual

def tableAddr (base : BitVec 64) : BitVec 64 :=
  base + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.riscvModulusOffset

abbrev code := genericCode
abbrev checked_image := Crypto.BlsFpNeg.RISCV64.Standard.Actual.checked_image
abbrev sail_image := Crypto.BlsFpNeg.RISCV64.Standard.Actual.sail_image
abbrev CallGrants := EntryGrants
abbrev call_grants := @entry_grants
abbrev SamePublic := EntryPublic
abbrev public_trace := @entry_public
abbrev effect := generic_effect

end Crypto.BlsFp2NegStandard.RISCV64.Coefficient
