import Proofs.BlsFp2Sqrt.RISCVNative

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr)

/-- The implementation may disclose whether the input admits a root.
    The linked base is shared and the fields list the remaining public values. -/
structure SamePublic {base : Addr} (left right : Invocation base) : Prop where
  input : (inputArea left.cpu).base = (inputArea right.cpu).base
  output : (outputArea left.cpu).base = (outputArea right.cpu).base
  stack : left.cpu.reg 2 = right.cpu.reg 2
  link : left.cpu.reg 1 = right.cpu.reg 1
  status : accepted left.cpu = accepted right.cpu

theorem SamePublic.refl {base : Addr} (c : Invocation base) : SamePublic c c := ⟨rfl, rfl, rfl, rfl, rfl⟩

end Crypto.BlsFp2Sqrt.RISCV64
