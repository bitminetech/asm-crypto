import Proofs.BlsSecretKey.X86Input
import Proofs.ModularAdd.X86Subtract

namespace Crypto.BlsSecretKey.X86_64

open X86
open Crypto.ChaCha20.X86_64 (relative)
open Crypto.P256.ModAdd (subWord)
open Crypto.P256.ModAdd.X86_64 (step_sbb_operand sub_borrow sbb_borrow)

def poolAddress (base : Val) : Val := base + BitVec.ofInt 64 modulusOffset

structure Comparison (s out : Cpu) (borrow : Bool) : Prop where
  carry : out.flags.cf = borrow
  memory : out.mem = s.mem
  live : out.ms = s.ms
  pc : out.rip = s.rip + 7#64
  kept : ∀ r ≠ .r10, out.regs.get r = s.regs.get r

set_option maxHeartbeats 1500000 in
theorem first_compare (s : Cpu) (base : Val) (position : s.rip = base + 0x27#64) (live : s.ms = none) :
    Comparison s (step (compareLimb .cmp .rax 0 0x27) s)
      (subWord (s.regs.get .rax) (s.mem.readSize .q (poolAddress base)) false).2 := by
  have place : 46#64 + BitVec.ofInt 64 (modulusOffset - 46) = BitVec.ofInt 64 modulusOffset := by
    decide +kernel
  constructor <;>
    simp [compareLimb, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.getReg,
      Cpu.readOperand, Cpu.readMem, Cpu.setRip, Cpu.setFlags, Ea.addr, Ea.offset, relative,
      position, place, poolAddress, BitVec.add_assoc, sub_borrow]

set_option maxHeartbeats 2200000 in
theorem next_compare (s : Cpu) (base : Val) (limb site : Nat) (live : s.ms = none)
    (position : s.rip = base + BitVec.ofNat 64 site)
    (offset : BitVec.ofNat 64 site + 7#64 + BitVec.ofInt 64 (modulusOffset + limb - (site + 7)) =
      BitVec.ofInt 64 modulusOffset + BitVec.ofNat 64 limb) :
    Comparison s (step (compareLimb .sbb .r10 limb site) s)
      (subWord (s.regs.get .r10) (s.mem.readSize .q (poolAddress base + BitVec.ofNat 64 limb)) s.flags.cf).2 := by
  have place (p : Val) :
      p + (BitVec.ofNat 64 site + (7#64 + BitVec.ofInt 64 (modulusOffset + limb - (site + 7)))) =
        poolAddress p + BitVec.ofNat 64 limb := by
    simpa [poolAddress, BitVec.add_assoc] using congrArg (p + ·) offset
  rw [compareLimb, step_sbb_operand]
  case live => exact live
  case unlocked => simp [Op.lockIllegal, Op.anyLocked, Operand.locked, Operand.isMem, relative]
  constructor <;>
    simp [Cpu.readOperand, Cpu.readMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.getReg,
      Ea.addr, Ea.offset, relative, Regs.get_set_ne, Regs.get_set_same, Value.writeView, Value.trunc,
      sbb_borrow, position, place, BitVec.add_assoc]
  intro r distinct
  simp [Regs.get_set_ne, distinct, Ne.symm distinct]

end Crypto.BlsSecretKey.X86_64
