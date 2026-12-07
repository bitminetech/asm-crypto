import Proofs.Ed25519PublicKey.RISCV64ReboundEncodeDispatch

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_zero)
open Crypto.Poly1305.RISCV64
open Crypto.Baseline (BorrowScope)

structure ReboundEncoderView (root entry : CPU) : Prop where
  pc : entry.pc = root.pc + 3952#64
  link : entry.reg 1#5 = root.pc + 62#64
  stack : entry.reg 2#5 = reservedStack root 192
  point : entry.reg 11#5 = reservedStack root 192 + 64#64
  dest : entry.reg 10#5 = root.reg 11#5

private theorem rootExpands_destination (s : CPU) :
    (publicKeyExpandEntry s).reg 8#5 = s.reg 11#5 := by
  have prior := execute_keeps_register publicKeySaveCode s 11#5 (by decide +kernel)
  have args (u : CPU) : (execute publicKeyExpandCall u).reg 8#5 = u.reg 11#5 := by
    simp (config := {decide := true}) [execute, publicKeyExpandCall, Op.step, scalar,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      CPU.reg, CPU.put, CPU.advance]
  exact (args _).trans prior

set_option maxRecDepth 8192 in
theorem reboundEncoderView {s expanded : CPU} {seed : Vector UInt8 32} {scope : BorrowScope}
    (expandedView : FullExpansionResult (publicKeyExpandEntry s) expanded seed)
    (point : ReboundPointView s expanded seed)
    (native : CallerPointMulRun scope s (reboundPointEntry expanded)) :
    ReboundEncoderView s (reboundEncodeEntry (mulReturned (reboundPointEntry expanded))) := by
  let call := reboundPointEntry expanded
  let done := mulReturned call
  obtain ⟨_, _, _, _, returned, _⟩ := native
  have pc : done.pc = s.pc + 54#64 := returned.returns.trans point.link
  have stack : done.reg 2#5 = reservedStack s 192 :=
    returned.stack.trans (point.stack.trans (by rfl))
  have saved : done.reg 8#5 = s.reg 11#5 :=
    (returned.regs ⟨1, by decide⟩).trans
      ((execute_keeps_register reboundPointCode expanded 8#5 (by decide +kernel)).trans
        ((expandedView.abi.saved ⟨1, by decide⟩).trans (rootExpands_destination s)))
  have out := reboundEncode_arguments done
  refine ⟨out.2.2.2.2.2.trans ?_, out.2.2.2.2.1.trans ?_,
    out.2.2.1.trans stack, out.2.1.trans (congrArg (· + 64#64) stack), out.1.trans saved⟩
  · rw [pc, BitVec.add_assoc]; rfl
  · rw [pc, BitVec.add_assoc]; rfl

end Crypto.Ed25519.PublicKey.RISCV64
