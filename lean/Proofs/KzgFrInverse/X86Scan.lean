import Proofs.KzgFrInverse.X86ExponentTable

namespace Crypto.Kzg.FrInverse.X86_64

open X86
open Crypto.Kzg.FrPow (ExponentWords inverseWords)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Invert.X86_64 (shiftByCL testLowBit shift_data test_data decrement decrement_effect)

def afterTest (kind : TestKind) (s : Cpu) :=
  step ⟨.jcc kind.condition kind.displacement, 2⟩ (step testLowBit (step shiftByCL s))

def readExponent (kind : TestKind) (s : Cpu) := afterTest kind (execute exponentPrefix s)

def ExponentLoaded (s : Cpu) (e : ExponentWords := inverseWords) : Prop :=
  ∀ j : Fin 4, s.mem.readSize .q (s.regs.get .rbp + BitVec.ofNat 64 (8 * j.val)) = e.word j.val

theorem after_test_keeps (kind : TestKind) (s : Cpu) (r : GPR) (outside : GPR.rax ≠ r) (live : s.ms = none)
    (target : canonical (s.rip + (7#64 + kind.displacement)) = true) :
    (afterTest kind s).regs.get r = s.regs.get r := by
  let shifted := step shiftByCL s
  let tested := step testLowBit shifted
  obtain ⟨_, shiftPC, shiftLive, _⟩ := shift_data s live
  obtain ⟨_, testPC, testLive, _⟩ := test_data shifted shiftLive
  have selected : tested.rip + 2#64 + kind.displacement = s.rip + (7#64 + kind.displacement) := by
    change (step testLowBit shifted).rip + 2#64 + kind.displacement = _
    rw [testPC, show shifted.rip = _ from shiftPC, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rw [← BitVec.add_assoc (2#64), ← BitVec.add_assoc (3#64)]
    rfl
  have alive : shifted.ms = none := shiftLive
  have flagsOnly : tested.regs = shifted.regs := by
    simp [tested, testLowBit, X86.step, Cpu.stopped, alive, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
      Cpu.setRip, Cpu.setFlags, Cpu.undefBit]
  have shiftKeeps : shifted.regs.get r = s.regs.get r := by
    by_cases zero : Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) = 0 <;>
      simp [shifted, shiftByCL, X86.step, Cpu.stopped, live, Op.lockIllegal, zero, Cpu.readOperand, Cpu.writeOperand,
        Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.undefBit, Cpu.setFlags, Regs.get_set_ne _ _ _ _ outside]
  change (step ⟨.jcc kind.condition kind.displacement, 2⟩ tested).regs.get r = _
  rw [step_jcc _ _ testLive (by intro _; rwa [selected])]
  change tested.regs.get r = _
  rw [flagsOnly]
  exact shiftKeeps

theorem read_exponent_effect (kind : TestKind) {e : ExponentWords} (s : Cpu) (i : Fin 256) (live : s.ms = none)
    (count : s.regs.get .r12 = BitVec.ofNat 64 i.val) (loaded : ExponentLoaded s e)
    (target : canonical (s.rip + (22#64 + kind.displacement)) = true) :
    let out := readExponent kind s
    out.rip = s.rip + (if kind.taken (e.value.testBit i.val) then 22#64 + kind.displacement else 22#64) ∧
      out.ms = none ∧ out.mem = s.mem ∧ out.regs.get .r12 = s.regs.get .r12 ∧ out.regs.get .rbp = s.regs.get .rbp := by
  let table := execute exponentPrefix s
  obtain ⟨pc, idx, gotLimb, running, memory, carryCounter, carryPointer⟩ := exponent_prefix s i live count
  have index : i.val / 64 < 4 := by have := i.isLt; omega
  have word : table.regs.get .rax = e.word (i.val / 64) := gotLimb.trans (loaded ⟨i.val / 64, index⟩)
  have addr : table.rip + (7#64 + kind.displacement) = s.rip + (22#64 + kind.displacement) := by
    change (execute exponentPrefix s).rip + _ = _
    rw [pc, BitVec.add_assoc, ← BitVec.add_assoc (15#64)]
    rfl
  have check : canonical (table.rip + (7#64 + kind.displacement)) = true := addr.symm ▸ target
  have bit := exponent_branch kind (e := e) table i running idx word check
  refine ⟨?_, bit.2.1, bit.2.2.trans memory, ?_, ?_⟩
  · change (afterTest kind table).rip = _
    have observed : (afterTest kind table).rip = table.rip +
        (if kind.taken (e.value.testBit i.val) then 7#64 + kind.displacement else 7#64) := bit.1
    rw [observed]
    cases kind.taken (e.value.testBit i.val) with
    | false =>
      change (execute exponentPrefix s).rip + 7#64 = _
      rw [pc, BitVec.add_assoc]
      rfl
    | true => exact addr
  · exact (after_test_keeps kind table .r12 (by decide) running check).trans carryCounter
  · exact (after_test_keeps kind table .rbp (by decide) running check).trans carryPointer

def afterScanFirst (s : Cpu) := readExponent .scan s
def afterScanLatch (s : Cpu) := step scanLatch (step decrement (afterScanFirst s))
def afterScan (s : Cpu) := readExponent .scan (afterScanLatch s)

private theorem latch_keeps_pointer (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (6#64 + (-28#64))) = true) :
    (step scanLatch (step decrement s)).regs.get .rbp = s.regs.get .rbp := by
  let next := step decrement s
  have effect := decrement_effect s live
  have valid : canonical (next.rip + 2#64 + (-28#64)) = true := by
    have address : next.rip = s.rip + 4#64 := congrArg Cpu.rip effect
    rw [address, BitVec.add_assoc, BitVec.add_assoc s.rip (4#64), ← BitVec.add_assoc (4#64)]
    exact target
  have running : next.ms = none := (congrArg Cpu.ms effect).trans live
  change (step scanLatch next).regs.get .rbp = _
  rw [scanLatch, step_jcc _ _ running (fun _ => valid)]
  change next.regs.get .rbp = _
  change (step decrement s).regs.get .rbp = _
  rw [effect, Regs.get_set_ne _ _ _ _ (by decide : GPR.r12 ≠ .rbp)]

theorem scan_effect (s : Cpu) (live : s.ms = none) (count : s.regs.get .r12 = 255#64) (loaded : ExponentLoaded s)
    (startCanonical : canonical s.rip = true)
    (roundCanonical : canonical (s.rip + 30#64) = true) :
    (afterScan s).rip = s.rip + 30#64 ∧ (afterScan s).regs.get .r12 = 254#64 ∧
      (afterScan s).mem = s.mem ∧ (afterScan s).ms = none := by
  let first := afterScanFirst s
  let back := afterScanLatch s
  have firstTarget : canonical (s.rip + (22#64 + TestKind.scan.displacement)) = true := roundCanonical
  obtain ⟨firstPC, firstLive, firstMem, firstCount, firstTable⟩ :=
    read_exponent_effect .scan s ⟨255, by decide⟩ live count loaded firstTarget
  have fellThrough : first.rip = s.rip + 22#64 := by
    change first.rip = s.rip + (if TestKind.scan.taken (inverseExponent.testBit 255) then
      22#64 + TestKind.scan.displacement else 22#64) at firstPC
    rw [leading_scan_bit] at firstPC
    exact firstPC
  have backTarget : canonical (first.rip + (6#64 + (-28#64))) = true := by
    rw [fellThrough, BitVec.add_assoc]
    change canonical (s.rip + 0#64) = true
    simpa only [BitVec.add_zero] using startCanonical
  have index : first.regs.get .r12 = 255#64 := firstCount.trans count
  obtain ⟨pc, cursor, memory, active⟩ := latch_effect first ⟨255, by decide⟩ (-28#64) firstLive index backTarget
  have backPC : back.rip = s.rip := by
    change back.rip = (if 0 < (255 : Nat) then first.rip + (6#64 + (-28#64)) else first.rip + 6#64) at pc
    rw [pc, if_pos (by decide : 0 < (255 : Nat)), fellThrough, BitVec.add_assoc]
    exact BitVec.add_zero s.rip
  have backCount : back.regs.get .r12 = 254#64 := by
    change back.regs.get .r12 = _ at cursor
    rw [cursor, index]
    rfl
  have backMemory : back.mem = s.mem := memory.trans firstMem
  have backTable : back.regs.get .rbp = s.regs.get .rbp :=
    (latch_keeps_pointer first firstLive backTarget).trans firstTable
  have secondLoaded : ExponentLoaded back := fun j => by
    rw [backMemory, backTable]
    exact loaded j
  have secondTarget : canonical (back.rip + (22#64 + TestKind.scan.displacement)) = true := by
    rw [backPC]
    exact firstTarget
  obtain ⟨lastPC, lastLive, lastMemory, lastCount, _⟩ :=
    read_exponent_effect .scan back ⟨254, by decide⟩ active backCount secondLoaded secondTarget
  refine ⟨?_, lastCount.trans backCount, lastMemory.trans backMemory, lastLive⟩
  change (afterScan s).rip = back.rip + (if TestKind.scan.taken (inverseExponent.testBit 254) then
    22#64 + TestKind.scan.displacement else 22#64) at lastPC
  rw [lastPC, second_scan_bit, backPC]
  rfl

end Crypto.Kzg.FrInverse.X86_64
