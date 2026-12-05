import Proofs.KzgFrInverse.X86Code
import Proofs.KzgFrPow.ExponentWords
import Proofs.X25519Invert.X86ExponentBranch

namespace Crypto.Kzg.FrInverse.X86_64

open X86
open Crypto.Kzg.FrPow (ExponentWords)
open Crypto.X25519.Invert.X86_64
  (shiftByCL testLowBit shift_data test_data decrement decrement_effect)

def scanBranch : Instr := ⟨.jcc .ne 8#64, 2⟩
def roundBranch : Instr := ⟨.jcc .e 18#64, 2⟩
def scanLatch : Instr := ⟨.jcc .ns (-28#64), 2⟩
def roundLatch : Instr := ⟨.jcc .ns (-63#64), 2⟩

theorem decoder_sites :
    powerAt 0x92 = some shiftByCL ∧ powerAt 0x95 = some testLowBit ∧ powerAt 0x97 = some scanBranch ∧
    powerAt 0xc1 = some shiftByCL ∧ powerAt 0xc4 = some testLowBit ∧ powerAt 0xc6 = some roundBranch ∧
    powerAt 0x99 = some decrement ∧ powerAt 0x9d = some scanLatch ∧
    powerAt 0xda = some decrement ∧ powerAt 0xde = some roundLatch := by
  decide +kernel

inductive TestKind where
  | scan | round

def TestKind.condition : TestKind → Cc
  | .scan => .ne
  | .round => .e

def TestKind.displacement : TestKind → BitVec 64
  | .scan => 8
  | .round => 18

def TestKind.taken (kind : TestKind) (bit : Bool) : Bool :=
  match kind with
  | .scan => bit
  | .round => !bit

theorem exponent_branch (kind : TestKind) {e : ExponentWords} (s : Cpu) (i : Fin 256) (live : s.ms = none)
    (counter : s.regs.get .rcx = BitVec.ofNat 64 i.val)
    (limb : s.regs.get .rax = e.word (i.val / 64))
    (canonicalTarget : canonical (s.rip + (7#64 + kind.displacement)) = true) :
    let out := step ⟨.jcc kind.condition kind.displacement, 2⟩ (step testLowBit (step shiftByCL s))
    out.rip = s.rip + (if kind.taken (e.value.testBit i.val) then 7#64 + kind.displacement else 7#64) ∧
      out.ms = none ∧ out.mem = s.mem := by
  let shifted := step shiftByCL s
  let tested := step testLowBit shifted
  obtain ⟨word, shiftPC, shiftLive, shiftMemory⟩ := shift_data s live
  obtain ⟨flag, testPC, testLive, testMemory⟩ := test_data shifted shiftLive
  have bit : (shifted.regs.get .rax).getLsbD 0 = e.value.testBit i.val := by
    change ((step shiftByCL s).regs.get .rax).getLsbD 0 = _
    have count : (BitVec.ofNat 64 i.val).toNat = i.val := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    rw [word, counter, limb, count, BitVec.getLsbD_ushiftRight, Nat.add_zero]
    exact e.bit_correct i.val i.isLt
  have checkedFlag : kind.condition.eval tested.flags = kind.taken (e.value.testBit i.val) := by
    change Cc.e.eval tested.flags = _ at flag
    cases kind
    · change Bool.not (Cc.e.eval tested.flags) = _
      rw [flag, bit]
      simp [TestKind.taken]
    · exact flag.trans (congrArg Bool.not bit)
  have selected : tested.rip + 2#64 = s.rip + 7#64 := by
    change (step testLowBit shifted).rip + 2#64 = _
    rw [testPC, show shifted.rip = _ from shiftPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have jump : tested.rip + 2#64 + kind.displacement = s.rip + (7#64 + kind.displacement) := by
    rw [selected, BitVec.add_assoc]
  change (step ⟨.jcc kind.condition kind.displacement, 2⟩ tested).rip = _ ∧
    (step ⟨.jcc kind.condition kind.displacement, 2⟩ tested).ms = _ ∧
    (step ⟨.jcc kind.condition kind.displacement, 2⟩ tested).mem = _
  rw [step_jcc _ _ testLive (by intro _; rwa [jump])]
  refine ⟨?_, testLive, testMemory.trans shiftMemory⟩
  change (if kind.condition.eval tested.flags then tested.rip + 2#64 + kind.displacement
    else tested.rip + 2#64) = _
  rw [checkedFlag, jump, selected]
  split <;> rfl

set_option maxRecDepth 8192 in
private theorem sign_now (i : Fin 256) (flags : Flags) :
    Cc.ns.eval (Flags.sub .q (BitVec.ofNat 64 i.val) 1#64 flags) = decide (0 < i.val) := by
  have checked : ∀ j : Fin 256, Cc.ns.eval (Flags.sub .q (BitVec.ofNat 64 j.val) 1#64 default) =
      decide (0 < j.val) := by decide +kernel
  exact checked i

theorem latch_effect (s : Cpu) (i : Fin 256) (disp : BitVec 64)
    (live : s.ms = none) (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (target : canonical (s.rip + (6#64 + disp)) = true) :
    let out := step ⟨.jcc .ns disp, 2⟩ (step decrement s)
    out.rip = (if 0 < i.val then s.rip + (6#64 + disp) else s.rip + 6#64) ∧
      out.regs.get .r12 = s.regs.get .r12 - 1#64 ∧ out.mem = s.mem ∧ out.ms = none := by
  let next := step decrement s
  have effect := decrement_effect s live
  have nextPC : next.rip = s.rip + 4#64 := congrArg Cpu.rip effect
  have nextLive : next.ms = none := (congrArg Cpu.ms effect).trans live
  have nextReg : next.regs.get .r12 = s.regs.get .r12 - 1#64 := by
    change (step decrement s).regs.get .r12 = _
    rw [effect, Regs.get_set_same]
  have nextMem : next.mem = s.mem := by
    change (step decrement s).mem = _
    rw [effect]
  have fallthrough : next.rip + 2#64 = s.rip + 6#64 := by rw [nextPC, BitVec.add_assoc]; rfl
  have branchPC : next.rip + 2#64 + disp = s.rip + (6#64 + disp) := by rw [fallthrough, BitVec.add_assoc]
  have flag : Cc.ns.eval next.flags = decide (0 < i.val) := by
    change Cc.ns.eval (step decrement s).flags = _
    rw [effect]
    change Cc.ns.eval (Flags.sub .q (s.regs.get .r12) 1#64 s.flags) = _
    rw [counter]
    exact sign_now i s.flags
  change (step ⟨.jcc .ns disp, 2⟩ next).rip = _ ∧
    (step ⟨.jcc .ns disp, 2⟩ next).regs.get .r12 = _ ∧
    (step ⟨.jcc .ns disp, 2⟩ next).mem = _ ∧ (step ⟨.jcc .ns disp, 2⟩ next).ms = _
  rw [step_jcc _ _ nextLive (by intro _; rw [branchPC]; exact target)]
  refine ⟨?_, nextReg, nextMem, nextLive⟩
  change (if Cc.ns.eval next.flags then next.rip + 2#64 + disp else next.rip + 2#64) = _
  rw [flag, branchPC, fallthrough]
  by_cases more : 0 < i.val <;> simp [more]

end Crypto.Kzg.FrInverse.X86_64
