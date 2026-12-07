import Proofs.SHA512Blocks.X86OrdinaryUpdateDescriptor
import Proofs.SHA512Blocks.X86UpdatePath

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (update)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText fragment_keepsOtherText
  observedDataGrants)

private theorem refillSkipped (s : Cpu) (live : s.ms = none)
    (empty : s.regs.get .r13 = 0#64) (target : canonical (s.rip + 94#64) = true) :
    let out := run skipRefill s
    out.rip = s.rip + 94#64 ∧ out.ms = none ∧ out.regs = s.regs ∧ out.mem = s.mem := by
  change let out := step ⟨.jcc .e 89#64, 2⟩ (step ⟨.bin .test .q (.reg .r13) (.reg .r13), 3⟩ s)
    out.rip = s.rip + 94#64 ∧ out.ms = none ∧ out.regs = s.regs ∧ out.mem = s.mem
  rw [step_test_reg_reg .q .r13 .r13 live,
    step_jcc _ _ (by exact live) (fun _ => by simpa only [BitVec.add_assoc] using target)]
  simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Cpu.getReg, Value.trunc_q, live, empty, BitVec.add_assoc]

private theorem blockGate (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 37#64) = true) :
    let out := run skipBlocks s
    let count := s.regs.get .r12 >>> 7
    out.rip = s.rip + (if count = 0#64 then 37#64 else 9#64) ∧ out.ms = none ∧
      out.regs = s.regs.set .rdx count ∧ out.mem = s.mem := by
  let mov : Instr := ⟨.mov .q (.reg .rdx) (.reg .r12), 3⟩
  let shift : Instr := ⟨.shift .shr .q (.reg .rdx) (.imm8 7#8), 4⟩
  let moved := step mov s
  let shifted := step shift moved
  let count := s.regs.get .r12 >>> 7
  have move : moved = {s with regs := s.regs.set .rdx (s.regs.get .r12), rip := s.rip + 3#64} := by
    simp [moved, mov, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Value.trunc_q]
  have shiftEffect : shifted.rip = s.rip + 7#64 ∧ shifted.ms = none ∧ shifted.flags.zf = decide (count = 0#64) ∧
      shifted.regs = s.regs.set .rdx count ∧ shifted.mem = s.mem := by
    simp (config := {decide := true}) [shifted, move, shift, step, Cpu.stopped, live, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setFlags, Cpu.setReg, Cpu.getReg,
      Flags.shiftCount, Flags.fromResult, Value.isZero, Value.trunc_q, Value.writeView, Regs.get_set_same,
      BitVec.add_assoc, count]
    unfold Flags.shiftFlags
    simp [Flags.fromResult, Value.isZero, Value.trunc_q]
    by_cases zero : s.regs.get .r12 >>> 7 = 0#64 <;> simp [zero]
  change let out := step ⟨.jcc .e 28#64, 2⟩ shifted
    out.rip = _ ∧ out.ms = none ∧ out.regs = _ ∧ out.mem = _
  rw [step_jcc _ _ shiftEffect.2.1 (fun _ => by rw [shiftEffect.1]; simpa only [BitVec.add_assoc] using target)]
  by_cases zero : count = 0#64 <;>
    simp [Cc.eval, shiftEffect.1, shiftEffect.2.1, shiftEffect.2.2.1, shiftEffect.2.2.2.1, shiftEffect.2.2.2.2,
      zero, BitVec.add_assoc, count] at *

structure OrdinaryUpdateGate (base : Val) (rights : Authority) (s : Cpu) (m : ByteList) : Prop where
  firstLive : (noRefill (updateEntry s)).ms = none
  firstPC : (noRefill (updateEntry s)).rip = base + 317#64
  refill : RepairedUpdateAccess (base + 176#64) rights (updateDescriptor (updateEntry s)) skipRefill
  gate : RepairedUpdateAccess (base + 176#64) rights (noRefill (updateEntry s)) skipBlocks
  text : Crypto.X86_64.FieldReplay.loaded update (base + 176#64) (noBlocks (updateEntry s))
  count : blockCount (updateEntry s) = BitVec.ofNat 64 m.bytes.size >>> 7
  pc : (noBlocks (updateEntry s)).rip = if blockCount (updateEntry s) = 0#64 then base + 354#64 else base + 326#64
  running : (noBlocks (updateEntry s)).ms = none
  stack : (noBlocks (updateEntry s)).regs.get .rsp = s.regs.get .rsp - 328#64
  context : (noBlocks (updateEntry s)).regs.get .rbx = s.regs.get .rsp - 264#64
  source : (noBlocks (updateEntry s)).regs.get .rbp = s.regs.get .rdi + BitVec.ofNat 64 m.offset
  length : (noBlocks (updateEntry s)).regs.get .r12 = BitVec.ofNat 64 m.bytes.size
  memory : (noBlocks (updateEntry s)).mem = (updateDescriptor (updateEntry s)).mem

set_option maxRecDepth 8192 in
theorem ordinaryUpdateGate {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (c : CallerEntry base s m extent auth) : OrdinaryUpdateGate base (logicalAuthority base s m extent) s m := by
  let rights := logicalAuthority base s m extent
  let desc := updateDescriptor (updateEntry s)
  let start := noRefill (updateEntry s)
  let endState := noBlocks (updateEntry s)
  have site := ordinaryUpdateDescriptor c
  have saved := ordinaryUpdateSave c
  have image := codeAuthority c update 176 (by decide +kernel)
  have oldCount := ordinarySavedCount c
  have empty : desc.regs.get .r13 = 0#64 :=
    (updateDescriptor_effect _ saved.live).count.trans (by rw [updateCountWord, oldCount]; rfl)
  have target : canonical (desc.rip + 94#64) = true := by
    rw [show desc.rip = _ from site.pc, BitVec.add_assoc]
    exact (by simpa only [BitVec.add_assoc] using (image.code 141 (by decide +kernel)).1)
  have skipped := refillSkipped desc site.live empty target
  have pos : desc.rip = base + 176#64 + 47#64 := by rw [show desc.rip = _ from site.pc, BitVec.add_assoc]; rfl
  have safeRefill : observedDataGrants rights skipRefill desc := by
    exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have refill := fragmentPlacement_fromText (show checkedFragment seedDecode update 47 skipRefill = true by decide +kernel)
    pos site.text image safeRefill skipped.2.1
  have ready : start.rip = base + 317#64 := by rw [show start.rip = _ from skipped.1, site.pc, BitVec.add_assoc]; rfl
  have jump : canonical (start.rip + 37#64) = true := by
    rw [ready, BitVec.add_assoc]
    exact (by simpa only [BitVec.add_assoc] using (image.code 178 (by decide +kernel)).1)
  have gate := blockGate start skipped.2.1 jump
  have cursor : start.rip = base + 176#64 + 141#64 := by rw [ready, BitVec.add_assoc]; rfl
  have safeGate : observedDataGrants rights skipBlocks start := by
    exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have code := fragment_keepsOtherText refill image site.text
  have placed := fragmentPlacement_fromText (show checkedFragment seedDecode update 141 skipBlocks = true by decide +kernel)
    cursor code image safeGate gate.2.1
  have regs : endState.regs = start.regs.set .rdx (start.regs.get .r12 >>> 7) := gate.2.2.1
  have stable (r : GPR) (hne : r ≠ .rdx) : endState.regs.get r = desc.regs.get r := by
    rw [regs, Regs.get_set_ne _ _ _ _ (Ne.symm hne), show start.regs = _ from skipped.2.2.1]
  have result : blockCount (updateEntry s) = start.regs.get .r12 >>> 7 := by
    change endState.regs.get .rdx = _
    rw [regs, Regs.get_set_same]
  refine ⟨skipped.2.1, ready, refill, placed, fragment_keepsOtherText placed image code,
    result.trans (congrArg (fun v : Val => v >>> 7) ((congrArg (fun r => r.get .r12) skipped.2.2.1).trans site.length)),
    ?_, gate.2.1, (stable .rsp (by decide)).trans site.stack, (stable .rbx (by decide)).trans site.context,
    (stable .rbp (by decide)).trans site.source, (stable .r12 (by decide)).trans site.length, gate.2.2.2.trans skipped.2.2.2⟩
  rw [show endState.rip = _ from gate.1, ← result, ready]
  split <;> rw [BitVec.add_assoc] <;> rfl

end Crypto.SHA512Blocks.X86_64.Caller
