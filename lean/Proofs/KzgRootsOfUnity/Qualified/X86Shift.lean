import Proofs.KzgRootsOfUnity.Qualified.X86Code
import Proofs.KzgRootsOfUnity.Shift

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86

def shiftCount (s : Cpu) : Nat := Flags.shiftCount .q ((s.getReg .b .rcx).setWidth 8)

theorem shift_count (s : Cpu) (k : Nat) (atMost : k ≤ 32)
    (count : s.regs.get .rcx = BitVec.ofNat 64 k) : shiftCount s = k := by
  simp [shiftCount, Flags.shiftCount, Cpu.getReg, Value.trunc, count, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show k < 256 by omega)]
  change (k &&& (2 ^ 8 - 1)) % 64 = k
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem shrd_effect (s : Cpu) (destination source : GPR) (live : s.ms = none) (k : Nat)
    (positive : 1 ≤ k) (small : k ≤ 32) (count : shiftCount s = k) :
    let out := X86.step (shrd destination source) s
    out.regs = s.regs.set destination (shiftWindow (s.regs.get destination) (s.regs.get source) k) ∧
    out.rip = s.rip + 4#64 ∧ out.mem = s.mem ∧ out.ms = none := by
  have nonzero : k ≠ 0 := by omega
  have within : ¬64 < k := by omega
  have count' : Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) = k := count
  simp (config := {decide := true}) [shrd, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    dshiftEncodable, dshiftMemUndefined, count', nonzero, within, Flags.dshiftRes, Flags.subResult,
    Value.trunc_q, Size.bits, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Cpu.setFlags, Cpu.undefBit, Value.writeView, shiftWindow]

set_option maxRecDepth 8192 in
theorem shr_top_effect (s : Cpu) (live : s.ms = none) (k : Nat)
    (positive : 1 ≤ k) (count : shiftCount s = k) :
    let out := X86.step shrTop s
    out.regs = s.regs.set .r11 (s.regs.get .r11 >>> k) ∧
    out.rip = s.rip + 3#64 ∧ out.mem = s.mem ∧ out.ms = none := by
  have nonzero : k ≠ 0 := by omega
  have count' : Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) = k := count
  simp [shrTop, X86.step, Cpu.stopped, live, Op.lockIllegal, count', nonzero, Value.trunc_q,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Cpu.setFlags, Cpu.undefBit, Value.writeView]

def afterExponentShift (s : Cpu) : Cpu := exponentShift.foldl (fun t op => X86.step op t) s

theorem exponent_shift_words (s : Cpu) (k : Nat) (positive : 1 ≤ k) (small : k ≤ 32)
    (count : s.regs.get .rcx = BitVec.ofNat 64 k) (live : s.ms = none) :
    let out := afterExponentShift s
    out.regs.get .r8 = shiftWindow (s.regs.get .r8) (s.regs.get .r9) k ∧
    out.regs.get .r9 = shiftWindow (s.regs.get .r9) (s.regs.get .r10) k ∧
    out.regs.get .r10 = shiftWindow (s.regs.get .r10) (s.regs.get .r11) k ∧
    out.regs.get .r11 = s.regs.get .r11 >>> k ∧
    out.rip = s.rip + 15#64 ∧ out.mem = s.mem ∧ out.ms = none := by
  let a := X86.step (shrd .r8 .r9) s
  let b := X86.step (shrd .r9 .r10) a
  let c := X86.step (shrd .r10 .r11) b
  let d := X86.step shrTop c
  obtain ⟨aRegs, aPc, aMem, aLive⟩ := shrd_effect s .r8 .r9 live k positive small (shift_count s k small count)
  have aCount : a.regs.get .rcx = BitVec.ofNat 64 k := by rw [aRegs]; simpa using count
  obtain ⟨bRegs, bPc, bMem, bLive⟩ := shrd_effect a .r9 .r10 aLive k positive small (shift_count a k small aCount)
  have bCount : b.regs.get .rcx = BitVec.ofNat 64 k := by rw [bRegs]; simpa using aCount
  obtain ⟨cRegs, cPc, cMem, cLive⟩ := shrd_effect b .r10 .r11 bLive k positive small (shift_count b k small bCount)
  have cCount : c.regs.get .rcx = BitVec.ofNat 64 k := by rw [cRegs]; simpa using bCount
  obtain ⟨dRegs, dPc, dMem, dLive⟩ := shr_top_effect c cLive k positive (shift_count c k small cCount)
  change d.regs.get .r8 = _ ∧ d.regs.get .r9 = _ ∧ d.regs.get .r10 = _ ∧ d.regs.get .r11 = _ ∧
    d.rip = _ ∧ d.mem = _ ∧ d.ms = none
  rw [dRegs, cRegs, bRegs, aRegs, dPc, cPc, bPc, aPc, dMem, cMem, bMem, aMem, dLive]
  simp (config := {decide := true}) [BitVec.add_assoc]

theorem exponent_shift_keeps (s : Cpu) (r : GPR) (outside : ∀ d ∈ [GPR.r8, .r9, .r10, .r11], d ≠ r)
    (k : Nat) (positive : 1 ≤ k) (small : k ≤ 32)
    (count : s.regs.get .rcx = BitVec.ofNat 64 k) (live : s.ms = none) :
    (afterExponentShift s).regs.get r = s.regs.get r := by
  let a := X86.step (shrd .r8 .r9) s
  let b := X86.step (shrd .r9 .r10) a
  let c := X86.step (shrd .r10 .r11) b
  let d := X86.step shrTop c
  obtain ⟨aRegs, _, _, aLive⟩ := shrd_effect s .r8 .r9 live k positive small (shift_count s k small count)
  have aCount : a.regs.get .rcx = BitVec.ofNat 64 k := by rw [aRegs]; simpa using count
  obtain ⟨bRegs, _, _, bLive⟩ := shrd_effect a .r9 .r10 aLive k positive small (shift_count a k small aCount)
  have bCount : b.regs.get .rcx = BitVec.ofNat 64 k := by rw [bRegs]; simpa using aCount
  obtain ⟨cRegs, _, _, cLive⟩ := shrd_effect b .r10 .r11 bLive k positive small (shift_count b k small bCount)
  have cCount : c.regs.get .rcx = BitVec.ofNat 64 k := by rw [cRegs]; simpa using bCount
  obtain ⟨dRegs, _, _, _⟩ := shr_top_effect c cLive k positive (shift_count c k small cCount)
  change d.regs.get r = _
  rw [dRegs, cRegs, bRegs, aRegs, Regs.get_set_ne _ _ _ _ (outside .r11 (by simp)),
    Regs.get_set_ne _ _ _ _ (outside .r10 (by simp)), Regs.get_set_ne _ _ _ _ (outside .r9 (by simp)),
    Regs.get_set_ne _ _ _ _ (outside .r8 (by simp))]

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
