import Proofs.Ed25519PointMul.X86Code
import Std.Tactic.BVDecide

namespace Crypto.Ed25519.PointMul.X86_64

open X86
open Crypto.Poly1305.X86_64 (step_mov move_effect)

def scalarAddress (s : Cpu) := s.regs.get .rbp + ((s.regs.get .r12 &&& 0xffffffff#64) >>> (3 : Nat))
def scalarSelected (s : Cpu) :=
  (s.mem.readSize .b (scalarAddress s) >>> ((s.regs.get .r12 &&& 7#64).toNat)).getLsbD 0

def maskMoveIndex : Instr := ⟨.mov .d (.reg .rax) (.reg .r12), 3⟩
def maskShiftIndex : Instr := ⟨.shift .shr .d (.reg .rax) (.imm8 3#8), 3⟩
def maskByteEA : Ea := {base := some .rbp, index := some .rax}
def maskReadByte : Instr := ⟨.movx .zero .d .b .rdx (.mem maskByteEA), 5⟩
def maskCountMove : Instr := ⟨.mov .d (.reg .rcx) (.reg .r12), 3⟩
def maskCountRestrict : Instr := ⟨.bin .and .d (.reg .rcx) (.imm 7#64), 3⟩

def maskedIndex (s : Cpu) := step maskShiftIndex (step maskMoveIndex s)
def maskedByte (s : Cpu) := step maskReadByte (maskedIndex s)
def copiedMaskCount (s : Cpu) := step maskCountMove (maskedByte s)

def mulMaskLoaded (s : Cpu) := run mulMaskLoad s
def mulMaskShifted (s : Cpu) := step mulScalarShift (mulMaskLoaded s)
def mulMaskBit (s : Cpu) := step mulMaskAnd (mulMaskShifted s)
def mulMaskSigned (s : Cpu) := step mulDecMask (mulMaskBit s)
def mulMasked (s : Cpu) := step mulClearIndex (mulMaskSigned s)

private abbrev view (s : Cpu) := (s.regs, s.rip, s.mem, s.ms)
@[local simp] private theorem qMask (w : Val) : w &&& Size.q.mask = w := BitVec.and_allOnes

theorem moveIndex_effect (s : Cpu) (live : s.ms = none) :
    view (step maskMoveIndex s) =
      (s.regs.set .rax (s.regs.get .r12 &&& 0xffffffff#64), s.rip + 3#64, s.mem, none) := by
  simp (config := {decide := true}) [view, maskMoveIndex, step, Cpu.stopped, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Value.writeView, Value.trunc, Size.mask, BitVec.and_assoc]

set_option maxHeartbeats 1000000 in
private theorem shiftIndex_effect (s : Cpu) (live : s.ms = none) :
    view (step maskShiftIndex s) =
      (s.regs.set .rax ((s.regs.get .rax &&& 0xffffffff#64) >>> (3 : Nat)), s.rip + 3#64, s.mem, none) := by
  have width (x : Val) : (((x &&& 0xffffffff#64) >>> (3 : Nat)) &&& 0xffffffff#64) =
      ((x &&& 0xffffffff#64) >>> (3 : Nat)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change ((x &&& 0xffffffff#64) >>> (3 : Nat)).toNat &&& (2 ^ 32 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    apply Nat.mod_eq_of_lt
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_and]
    change (x.toNat &&& (2 ^ 32 - 1)) >>> 3 < 2 ^ 32
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact (Nat.shiftRight_le _ _).trans_lt (Nat.mod_lt _ (by decide))
  simp (config := {decide := true}) [view, maskShiftIndex, step, Cpu.stopped, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, Flags.shiftCount, Value.writeView, Value.trunc, Size.mask, width, BitVec.and_assoc, BitVec.and_self]

theorem maskedIndex_effect (s : Cpu) (live : s.ms = none) :
    view (maskedIndex s) = (s.regs.set .rax ((s.regs.get .r12 &&& 0xffffffff#64) >>> (3 : Nat)), s.rip + 6#64, s.mem, none) := by
  let copied := step maskMoveIndex s
  have first := moveIndex_effect s live
  have copiedLive : copied.ms = none := congrArg (fun v => v.2.2.2) first
  have regs : copied.regs = s.regs.set .rax (s.regs.get .r12 &&& 0xffffffff#64) := congrArg Prod.fst first
  have pc : copied.rip = s.rip + 3#64 := congrArg (fun v => v.2.1) first
  have mem : copied.mem = s.mem := congrArg (fun v => v.2.2.1) first
  change view (step maskShiftIndex copied) = _
  rw [shiftIndex_effect _ copiedLive, regs, pc, mem, Regs.get_set_same, Regs.set_set_same, BitVec.add_assoc, BitVec.and_assoc, BitVec.and_self]
  rfl

theorem maskReadByte_effect (s : Cpu) (live : s.ms = none) :
    view (step maskReadByte s) =
      (s.regs.set .rdx (s.mem.readSize .b (s.regs.get .rbp + s.regs.get .rax)), s.rip + 5#64, s.mem, none) := by
  rw [maskReadByte, step_movx_memsrc .zero .d .b .rdx _ live rfl]
  simp [view, Cpu.readMem, Value.writeView, Value.trunc, Value.zext, maskByteEA, Ea.addr,
    Ea.offset, Scale.toVal, Mem.readSize, Mem.readN, Size.bytes, Size.mask, live]
  congr 1
  generalize s.mem.read (s.regs.get .rbp + s.regs.get .rax) = byte
  revert byte
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem maskCount_effect (s : Cpu) (live : s.ms = none) :
    view (step maskCountRestrict (step maskCountMove s)) =
      (s.regs.set .rcx (s.regs.get .r12 &&& 7#64), s.rip + 6#64, s.mem, none) := by
  simp (config := {decide := true}) [view, maskCountRestrict, maskCountMove, step,
    Cpu.stopped, live, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.trunc,
    Value.writeView, Size.mask, Regs.get_set_same, Regs.set_set_same, BitVec.and_assoc]
  ac_rfl

structure MaskLoadedView (s out : Cpu) : Prop where
  byte : out.regs.get .rdx = s.mem.readSize .b (scalarAddress s)
  count : out.regs.get .rcx = s.regs.get .r12 &&& 7#64
  index : out.regs.get .r12 = s.regs.get .r12
  stack : out.regs.get .rsp = s.regs.get .rsp
  memory : out.mem = s.mem
  pc : out.rip = s.rip + 17#64
  live : out.ms = none
  preserves : ∀ r : GPR, r ≠ .rax → r ≠ .rdx → r ≠ .rcx → out.regs.get r = s.regs.get r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem mulMaskLoaded_effect (s : Cpu) (live : s.ms = none) : MaskLoadedView s (mulMaskLoaded s) := by
  have index := maskedIndex_effect s live
  have read := maskReadByte_effect (maskedIndex s) (congrArg (fun v => v.2.2.2) index)
  have loaded : view (maskedByte s) =
      (((s.regs.set .rax ((s.regs.get .r12 &&& 0xffffffff#64) >>> (3 : Nat))).set .rdx (s.mem.readSize .b (scalarAddress s))),
        s.rip + 11#64, s.mem, none) := by
    change view (step maskReadByte (maskedIndex s)) = _
    rw [read, show (maskedIndex s).regs = _ from congrArg Prod.fst index,
      show (maskedIndex s).mem = _ from congrArg (fun v => v.2.2.1) index,
      show (maskedIndex s).rip = _ from congrArg (fun v => v.2.1) index, Regs.get_set_ne _ _ _ _ (by decide),
      Regs.get_set_same, BitVec.add_assoc]
    rfl
  have count := maskCount_effect (maskedByte s) (congrArg (fun v => v.2.2.2) loaded)
  have full : view (mulMaskLoaded s) =
      ((((s.regs.set .rax ((s.regs.get .r12 &&& 0xffffffff#64) >>> (3 : Nat))).set .rdx (s.mem.readSize .b (scalarAddress s))).set .rcx
        (s.regs.get .r12 &&& 7#64)), s.rip + 17#64, s.mem, none) := by
    change view (step maskCountRestrict (step maskCountMove (maskedByte s))) = _
    rw [count, show (maskedByte s).regs = _ from congrArg Prod.fst loaded,
      show (maskedByte s).rip = _ from congrArg (fun v => v.2.1) loaded,
      show (maskedByte s).mem = _ from congrArg (fun v => v.2.2.1) loaded]
    simp (config := {decide := true}) [Regs.get_set_ne, BitVec.add_assoc]
  have regs : (mulMaskLoaded s).regs = _ := congrArg Prod.fst full
  refine ⟨?_, ?_, ?_, ?_, congrArg (fun v => v.2.2.1) full, congrArg (fun v => v.2.1) full,
    congrArg (fun v => v.2.2.2) full, ?_⟩
  all_goals try simp (config := {decide := true}) [regs, Regs.get_set_same, Regs.get_set_ne]
  intro r a d c
  simp only [Regs.get_set_ne _ _ _ _ (Ne.symm c), Regs.get_set_ne _ _ _ _ (Ne.symm d), Regs.get_set_ne _ _ _ _ (Ne.symm a)]


private theorem count32 (s : Cpu) : Flags.shiftCount .d ((s.getReg .b .rcx).setWidth 8) =
    (s.regs.get .rcx).toNat % 32 := by
  rw [show s.getReg .b .rcx = s.regs.get .rcx &&& 255#64 by rfl]
  simp only [Flags.shiftCount, BitVec.toNat_setWidth, BitVec.toNat_and]
  change (((s.regs.get .rcx).toNat &&& 255) % 256) % 32 = _
  rw [show (s.regs.get .rcx).toNat &&& 255 = (s.regs.get .rcx).toNat % 256 from
    Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.mod_mod, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 256)]

def low32 (x : Val) := x &&& 0xffffffff#64

set_option maxHeartbeats 1000000 in
theorem maskScalarShift_effect (s : Cpu) (live : s.ms = none)
    (small : (s.regs.get .rcx).toNat < 8) (byte : low32 (s.regs.get .rdx) = s.regs.get .rdx) :
    view (step mulScalarShift s) =
      (s.regs.set .rdx (s.regs.get .rdx >>> (s.regs.get .rcx).toNat), s.rip + 2#64, s.mem, none) := by
  have mod : (s.regs.get .rcx).toNat % 32 = (s.regs.get .rcx).toNat := Nat.mod_eq_of_lt (by omega)
  have mask : ∀ c < 8, low32 (s.regs.get .rdx >>> c) = s.regs.get .rdx >>> c := by
    intro c _
    have modMask (n : Nat) : n &&& 4294967295 = n % (2 ^ 32) :=
      Nat.and_two_pow_sub_one_eq_mod n 32
    have smallWord : (s.regs.get .rdx).toNat < 2 ^ 32 := by
      have h := congrArg BitVec.toNat byte
      change (s.regs.get .rdx).toNat &&& 4294967295 = _ at h
      rw [modMask] at h
      exact h ▸ Nat.mod_lt _ (by decide)
    apply BitVec.eq_of_toNat_eq
    unfold low32
    rw [BitVec.toNat_and]
    change (s.regs.get .rdx >>> c).toNat &&& 4294967295 = _
    rw [modMask, BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt]
    exact (Nat.shiftRight_le _ _).trans_lt smallWord
  simp only [view, mulScalarShift, step, Cpu.stopped, live, Op.lockIllegal, Bool.false_eq_true, if_false,
    Option.isSome_none, count32, mod]
  by_cases zero : (s.regs.get .rcx).toNat = 0
  · simp_all [Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.trunc,
      Value.writeView, Size.mask, low32]
  · simp_all [Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
      Cpu.undefBit, Cpu.setFlags, Value.trunc, Value.writeView, Size.mask, low32]

theorem maskAnd_effect (s : Cpu) (live : s.ms = none) :
    view (step mulMaskAnd s) = (s.regs.set .rdx (s.regs.get .rdx &&& 1#64), s.rip + 3#64, s.mem, none) := by
  simp (config := {decide := true}) [view, mulMaskAnd, step, Cpu.stopped, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Cpu.undefBit, Value.trunc, Value.writeView, Size.mask, BitVec.and_assoc]

theorem maskDec_effect (s : Cpu) (live : s.ms = none) :
    view (step mulDecMask s) = (s.regs.set .rdx (s.regs.get .rdx - 1#64), s.rip + 3#64, s.mem, none) := by
  simp [view, mulDecMask, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.trunc, Value.writeView, Flags.subResult]

theorem maskClear_effect (s : Cpu) (live : s.ms = none) :
    view (step mulClearIndex s) = (s.regs.set .rcx 0#64, s.rip + 2#64, s.mem, none) := by
  simp (config := {decide := true}) [view, mulClearIndex, step, Cpu.stopped, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Cpu.undefBit, Value.trunc, Value.writeView, Size.mask]

theorem byteFits (s : Cpu) (p : Val) : low32 (s.mem.readSize .b p) = s.mem.readSize .b p := by
  simp [Mem.readSize, Mem.readN, Size.bytes, low32]
  generalize s.mem.read p = x
  revert x
  decide +kernel

theorem countFits (x : Val) : (x &&& 7#64).toNat < 8 := by
  rw [BitVec.toNat_and]
  change x.toNat &&& 7 < 8
  rw [Nat.and_two_pow_sub_one_eq_mod _ 3]
  exact Nat.mod_lt _ (by decide)

private theorem decBit (x : Val) : (x &&& 1#64) - 1#64 = if x.getLsbD 0 then 0#64 else -1#64 := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases x.getLsbD 0 <;> decide +kernel

structure MaskResult (s out : Cpu) : Prop where
  mask : out.regs.get .rdx = if scalarSelected s then 0#64 else -1#64
  cursor : out.regs.get .rcx = 0#64
  index : out.regs.get .r12 = s.regs.get .r12
  stack : out.regs.get .rsp = s.regs.get .rsp
  memory : out.mem = s.mem
  pc : out.rip = s.rip + 27#64
  live : out.ms = none
  preserves : ∀ r : GPR, r ≠ .rax → r ≠ .rdx → r ≠ .rcx → out.regs.get r = s.regs.get r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem mulMasked_effect (s : Cpu) (live : s.ms = none) : MaskResult s (mulMasked s) := by
  have first := mulMaskLoaded_effect s live
  have small : ((mulMaskLoaded s).regs.get .rcx).toNat < 8 := by
    rw [first.count]
    exact countFits (s.regs.get .r12)
  have byte : low32 ((mulMaskLoaded s).regs.get .rdx) = (mulMaskLoaded s).regs.get .rdx := by
    rw [first.byte]
    exact byteFits s (scalarAddress s)
  have shift := maskScalarShift_effect (mulMaskLoaded s) first.live small byte
  have maskedShiftLive : (mulMaskShifted s).ms = none := congrArg (fun v => v.2.2.2) shift
  have bit := maskAnd_effect (mulMaskShifted s) maskedShiftLive
  have maskBitLive : (mulMaskBit s).ms = none := congrArg (fun v => v.2.2.2) bit
  have neg := maskDec_effect (mulMaskBit s) maskBitLive
  have maskNegLive : (mulMaskSigned s).ms = none := congrArg (fun v => v.2.2.2) neg
  have clear := maskClear_effect (mulMaskSigned s) maskNegLive
  have shiftedRegs : (mulMaskShifted s).regs = _ := congrArg Prod.fst shift
  have bitRegs : (mulMaskBit s).regs = _ := congrArg Prod.fst bit
  have negRegs : (mulMaskSigned s).regs = _ := congrArg Prod.fst neg
  have resultRegs : (mulMasked s).regs = _ := congrArg Prod.fst clear
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, congrArg (fun v => v.2.2.2) clear, ?_⟩
  · rw [resultRegs, Regs.get_set_ne _ _ _ _ (by decide), negRegs, Regs.get_set_same, bitRegs,
      Regs.get_set_same, shiftedRegs, Regs.get_set_same, first.byte, first.count, decBit]
    rfl
  · rw [resultRegs, Regs.get_set_same]
  · simpa (config := {decide := true}) [resultRegs, negRegs, bitRegs, shiftedRegs, Regs.get_set_ne] using first.index
  · simpa (config := {decide := true}) [resultRegs, negRegs, bitRegs, shiftedRegs, Regs.get_set_ne] using first.stack
  · exact (congrArg (fun v => v.2.2.1) clear).trans ((congrArg (fun v => v.2.2.1) neg).trans
      ((congrArg (fun v => v.2.2.1) bit).trans ((congrArg (fun v => v.2.2.1) shift).trans first.memory)))
  · have pc₁ : (mulMaskShifted s).rip = _ := congrArg (fun v => v.2.1) shift
    have pc₂ : (mulMaskBit s).rip = _ := congrArg (fun v => v.2.1) bit
    have pc₃ : (mulMaskSigned s).rip = _ := congrArg (fun v => v.2.1) neg
    have pc₄ : (mulMasked s).rip = _ := congrArg (fun v => v.2.1) clear
    rw [pc₄, pc₃, pc₂, pc₁, first.pc]
    simp only [BitVec.add_assoc]
    rfl

  · intro r a d c
    rw [resultRegs, Regs.get_set_ne _ _ _ _ (Ne.symm c), negRegs, Regs.get_set_ne _ _ _ _ (Ne.symm d),
      bitRegs, Regs.get_set_ne _ _ _ _ (Ne.symm d), shiftedRegs, Regs.get_set_ne _ _ _ _ (Ne.symm d)]
    exact first.preserves r a d c

theorem maskSuffix_pcs (s : Cpu) (live : s.ms = none) :
    (mulMaskShifted s).rip = s.rip + 19#64 ∧ (mulMaskBit s).rip = s.rip + 22#64 ∧
      (mulMaskSigned s).rip = s.rip + 25#64 := by
  have start := mulMaskLoaded_effect s live
  have small : ((mulMaskLoaded s).regs.get .rcx).toNat < 8 := by
    rw [start.count]
    exact countFits (s.regs.get .r12)
  have byte : low32 ((mulMaskLoaded s).regs.get .rdx) = (mulMaskLoaded s).regs.get .rdx := by
    rw [start.byte]
    exact byteFits s (scalarAddress s)
  have shift := maskScalarShift_effect (mulMaskLoaded s) start.live small byte
  have bit := maskAnd_effect (mulMaskShifted s) (congrArg (fun v => v.2.2.2) shift)
  have neg := maskDec_effect (mulMaskBit s) (congrArg (fun v => v.2.2.2) bit)
  have a : (mulMaskShifted s).rip = s.rip + 19#64 := by
    rw [show (mulMaskShifted s).rip = _ from congrArg (fun v => v.2.1) shift, start.pc, BitVec.add_assoc]
    rfl
  have b : (mulMaskBit s).rip = s.rip + 22#64 := by
    rw [show (mulMaskBit s).rip = _ from congrArg (fun v => v.2.1) bit, a, BitVec.add_assoc]
    rfl
  have c : (mulMaskSigned s).rip = s.rip + 25#64 := by
    rw [show (mulMaskSigned s).rip = _ from congrArg (fun v => v.2.1) neg, b, BitVec.add_assoc]
    rfl
  exact ⟨a, b, c⟩


end Crypto.Ed25519.PointMul.X86_64
