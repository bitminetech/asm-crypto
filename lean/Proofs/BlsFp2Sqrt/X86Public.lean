import Proofs.BlsFp2Sqrt.X86Schedule

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86

/-- The implementation may disclose whether the input admits a root.
    The linked base is shared and the fields list the remaining public values. -/
structure SamePublic {base : Val} (left right : Invocation base) : Prop where
  input : (inputArea left.cpu).base = (inputArea right.cpu).base
  output : (outputArea left.cpu).base = (outputArea right.cpu).base
  stack : left.cpu.regs.get .rsp = right.cpu.regs.get .rsp
  link : left.cpu.mem.readSize .q (returnArea left.cpu).base =
    right.cpu.mem.readSize .q (returnArea right.cpu).base
  status : accepted left.cpu = accepted right.cpu

theorem SamePublic.refl {base : Val} (c : Invocation base) : SamePublic c c := ⟨rfl, rfl, rfl, rfl, rfl⟩

end Crypto.BlsFp2Sqrt.X86_64
