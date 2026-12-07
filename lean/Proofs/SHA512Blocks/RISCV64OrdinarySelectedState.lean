import Proofs.SHA512Blocks.RISCV64OrdinaryPadSelection

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr Instruction Branch)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64

theorem chooseEffect (s : CPU) (n : Addr) (count : s.mem.read64 (s.reg 8#5 + 64#64) = n) :
    let out := execute chooseShortCode s
    out.pc = s.pc + (if (n &&& 127#64).toNat < 112 then 50#64 else 16#64) ∧
      out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 8#5 = s.reg 8#5 ∧
      out.reg 9#5 = s.reg 9#5 ∧ out.reg 18#5 = s.reg 18#5 := by
  have raw : s.mem.read64 (s.regs[8] + 64#64) = n := by simpa [CPU.reg] using count
  rw [BitVec.toNat_and]
  change (execute chooseShortCode s).pc = _ ∧ _
  by_cases small : n.toNat &&& 127 < 112 <;>
    simp (config := {decide := true}) [chooseShortCode, seedFinalChooseBlockAt, seedFinalChooseBlock,
      execute, Crypto.SHA512Block.RISCV64.scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Branch.taken, CPU.put, CPU.reg, CPU.advance,
      Crypto.RISCV64.Width.load, BitVec.ult, BitVec.lt_def, raw, small, BitVec.add_assoc]

abbrev chosenState {base : Addr} (c : Invocation base) := selected (markEntry c) c.message.bytes.size

structure SelectedView {base : Addr} (c : Invocation base) : Prop where
  pc : (chosenState c).pc = base + 464#64 + (if c.message.bytes.size % 128 < 112 then 128#64 else 94#64)
  context : (chosenState c).reg 8#5 = c.view.reg 2#5 - 320#64
  digest : (chosenState c).reg 9#5 = c.view.reg 11#5
  stack : (chosenState c).reg 2#5 = c.view.reg 2#5 - 432#64
  buffer : (chosenState c).reg 18#5 = c.view.reg 2#5 - 320#64 + 72#64
  count : (chosenState c).mem.read64 ((chosenState c).reg 8#5 + 64#64) = BitVec.ofNat 64 c.message.bytes.size

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2100000 in
theorem ordinarySelectedView {base : Addr} (c : Invocation base) : SelectedView c := by
  let s := padDone c
  let out := chosenState c
  let n := c.message.bytes.size
  have padded := ordinaryPaddedView c
  have view := chooseEffect s (BitVec.ofNat 64 n) padded.count
  have rem : (BitVec.ofNat 64 n &&& 127#64).toNat = n % 128 := by
    rw [countMask, BitVec.toNat_ofNat]
    have small : n % 128 < 128 := Nat.mod_lt _ (by decide)
    exact Nat.mod_eq_of_lt (by omega)
  have count : out.mem.read64 (out.reg 8#5 + 64#64) = BitVec.ofNat 64 n := by
    rw [show out.mem = _ from view.2.1, show out.reg 8#5 = _ from view.2.2.2.1]
    exact padded.count
  refine ⟨?_, view.2.2.2.1.trans padded.context, view.2.2.2.2.1.trans padded.digest,
    view.2.2.1.trans padded.stack, view.2.2.2.2.2.trans padded.buffer, count⟩
  change out.pc = _
  rw [show out.pc = _ from view.1, show s.pc = _ from padded.pc, rem, BitVec.add_assoc]
  split <;> rfl

end Crypto.SHA512Blocks.RISCV64.Caller
