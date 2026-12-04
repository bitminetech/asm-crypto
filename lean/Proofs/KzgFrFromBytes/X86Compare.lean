import Proofs.KzgFrFromBytes.X86Code
import Proofs.KzgFrFromBytes.Compare
import Proofs.ModularAdd.X86Subtract
import Proofs.Poly1305.X86AeadCode

namespace Crypto.Kzg.FrFromBytes.X86_64

open X86
open Crypto.P256.ModAdd (Words subWord subLimbs)
open Crypto.P256.ModAdd.X86_64 (step_sub_operand step_sbb_operand sub_borrow sbb_borrow)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord execute_append)
open Crypto.X86_64 (byteView_read64)

def modulusAddress (base : Val) : Val := base + BitVec.ofNat 64 (x86R2Offset - 72)

structure WordComparison (s out : Cpu) (base : Val) (limb site : Nat) (borrow : Bool) : Prop where
  result : out.flags.cf = (subWord (s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 limb))
    (s.mem.readSize .q (modulusAddress base + BitVec.ofNat 64 limb)) borrow).2
  pc : out.rip = base + BitVec.ofNat 64 (site + 7)
  memory : out.mem = s.mem
  stack : out.regs.get .rsp = s.regs.get .rsp
  preserved : ∀ r ≠ .rax, out.regs.get r = s.regs.get r
  live : out.ms = none

theorem word_load (s : Cpu) (off len : Nat) (live : s.ms = none) :
    step (loadWord .rax .rsp (BitVec.ofNat 64 off) len) s = {s with
      regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 off))
      rip := s.rip + BitVec.ofNat 64 len} := by
  rw [loadWord, step_mov_reg_mem _ _ _ live rfl]
  simp [Cpu.setReg, Cpu.getReg, Value.writeView, Ea.addr, Ea.offset, fromReg]

theorem rip_address (base : Val) (limb site : Nat) (within : site + 7 ≤ x86R2Offset - 72 + limb) :
    base + BitVec.ofNat 64 site + BitVec.ofNat 64 7 + BitVec.ofNat 64 (x86R2Offset - 72 + limb - (site + 7)) =
      modulusAddress base + BitVec.ofNat 64 limb := by
  simp only [modulusAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
  change base + BitVec.ofNat 64 (site + 7 + (x86R2Offset - 72 + limb - (site + 7))) =
    base + BitVec.ofNat 64 (x86R2Offset - 72 + limb)
  have shifted : site + 7 + (x86R2Offset - 72 + limb - (site + 7)) = x86R2Offset - 72 + limb := by omega
  rw [shifted]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem word_compare (s : Cpu) (base : Val) (limb site loadWidth : Nat) (useCarry : Bool)
    (pc : s.rip + BitVec.ofNat 64 loadWidth = base + BitVec.ofNat 64 site)
    (within : site + 7 ≤ x86R2Offset - 72 + limb) (live : s.ms = none) :
    WordComparison s (execute (compareWord (if useCarry then .sbb else .sub) limb site loadWidth) s)
      base limb site (if useCarry then s.flags.cf else false) := by
  have address := rip_address base limb site within
  simp only [BitVec.add_assoc] at address
  change base + (BitVec.ofNat 64 site + (7#64 + BitVec.ofNat 64
    (x86R2Offset - 72 + limb - (site + 7)))) = _ at address
  cases useCarry <;> simp only [compareWord, Bool.false_eq_true, Bool.true_eq, if_true, if_false,
    execute, List.foldl_cons, List.foldl_nil, word_load _ _ _ live]
  · rw [step_sub_operand]
    case live => exact live
    case unlocked => simp [Op.lockIllegal, Op.anyLocked, Operand.locked]
    constructor <;> simp [Cpu.readOperand, Cpu.readMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.getReg, Ea.addr, Ea.offset,
      Regs.get_set_same, Regs.get_set_ne, Value.writeView, Value.trunc, sub_borrow, live,
      pc, address, BitVec.ofNat_add, BitVec.add_assoc]
    intro r different
    simp [Regs.get_set_ne, different, Ne.symm different]
  · rw [step_sbb_operand]
    case live => exact live
    case unlocked => simp [Op.lockIllegal, Op.anyLocked, Operand.locked]
    constructor <;> simp [Cpu.readOperand, Cpu.readMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.getReg, Ea.addr, Ea.offset,
      Regs.get_set_same, Regs.get_set_ne, Value.writeView, Value.trunc, sbb_borrow, live,
      pc, address, BitVec.ofNat_add, BitVec.add_assoc]
    intro r different
    simp [Regs.get_set_ne, different, Ne.symm different]

end Crypto.Kzg.FrFromBytes.X86_64
