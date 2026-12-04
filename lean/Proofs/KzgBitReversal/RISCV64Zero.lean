import Proofs.KzgBitReversal.RISCV64Code
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.KzgBitReversal.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.Poly1305.RISCV64 (Op Replay loaded decodeAt fetch_loaded CodeGrants executableAt)

private def returnOp : Op := scalar .ret 2

private theorem guard_decoded : decodeAt riscvInstructions 0 = some zeroSize := by decide +kernel
private theorem return_decoded : decodeAt riscvInstructions 98 = some returnOp := by decide +kernel

private theorem guard_taken (s : CPU) (zero : s.reg 12#5 = 0#64) :
    zeroSize.step s = { s with pc := s.pc + 98 } := by
  have zeroReg : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp [zeroSize, Op.step, scalar, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken,
    zeroReg, zero]

private theorem returned (s : CPU) :
    returnOp.step (.mk (s.pc + 98) s.regs s.mem) = {s with pc := s.reg 1 &&& ~~~(1 : Addr)} := by
  rfl

theorem zero_size_replay {base : Addr} (s : CPU) (atEntry : s.pc = base)
    (code : loaded riscvInstructions base s) (grants : CodeGrants riscvInstructions base s)
    (zero : s.reg 12#5 = 0#64) :
    Replay riscvInstructions base s [zeroSize, returnOp] [[.fetch s.pc 2], [.fetch (s.pc + 98) 2]]
      {s with pc := s.reg 1 &&& ~~~(1 : Addr)} := by
  have guardPC : s.pc = base + BitVec.ofNat 64 0 := by simpa using atEntry
  have guardFetch := fetch_loaded code guardPC (by decide : 0 < 2 ^ 64) guard_decoded
  have guardAccess : zeroSize.accesses s = [.fetch s.pc 2] := rfl
  have guardAllowed : (Access.fetch s.pc 2).permitted s.mem = true :=
    executableAt grants 0 2 guardPC (by decide) (by decide +kernel)
  rw [← guardAccess]
  apply Replay.step guardFetch (by simpa only [guardAccess, List.all_cons, List.all_nil, Bool.and_true] using guardAllowed)
  rw [guard_taken s zero]
  let mid : CPU := {s with pc := s.pc + 98}
  have returnPC : mid.pc = base + BitVec.ofNat 64 98 := by
    simpa only [mid] using congrArg (· + 98#64) atEntry
  have returnFetch := fetch_loaded (s := mid) code returnPC (by decide : 98 < 2 ^ 64) return_decoded
  have returnAccess : returnOp.accesses mid = [.fetch (s.pc + 98) 2] := rfl
  have returnAllowed : (Access.fetch mid.pc 2).permitted mid.mem = true :=
    executableAt (show CodeGrants riscvInstructions base mid from ⟨grants.align, grants.executable⟩) 98 2 returnPC
      (by decide) (by decide +kernel)
  rw [← returnAccess]
  rw [← returned s]
  exact Replay.step returnFetch
    (by
      change (returnOp.accesses mid).all (Access.permitted mid.mem) = true
      simpa only [returnAccess, List.all_cons, List.all_nil, Bool.and_true] using returnAllowed)
    (Replay.nil _)

end Crypto.KzgBitReversal.RISCV64
