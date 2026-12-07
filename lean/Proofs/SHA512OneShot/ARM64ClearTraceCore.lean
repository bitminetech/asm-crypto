import Proofs.SHA512OneShot.ARM64FinalClear
import Proofs.Ed25519PublicKey.ARM64LinkedMemoryFrameCore

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_canWrite)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine checkStraightLine_permitted localInstruction routineImage)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded addWithCarry64_add)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay linkedInstruction)

private theorem clearLinkedForms {code : List Arm64.Instr} (forms : code.all localInstruction = true) :
    code.all linkedInstruction = true := by
  apply List.all_eq_true.mpr
  intro i member
  simp [linkedInstruction, List.all_eq_true.mp forms i member]

private def clearEvents (pc sp address : Word) (last : Bool) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, [⟨true, address, 8⟩]⟩, ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩,
    ⟨pc + 8#64, pc + 12#64, sp, sp, []⟩, ⟨pc + 12#64, pc + (if last then 16#64 else 0#64), sp, sp, []⟩]

set_option maxRecDepth 8192 in
private theorem clearObserved (s : Arm64.State) (i : Fin 14)
    (index : s.readReg64 .x10 = BitVec.ofNat 64 (8 * i.val))
    (grant : s.mem.canWrite (s.readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents clearWord s = clearEvents s.pc s.sp (s.readReg64 .x21 + BitVec.ofNat 64 (8 * i.val))
      (decide (i.val + 1 = 14)) := by
  have bound : ∀ k : Fin 14, Arm64.ConditionHolds .CC
      (Arm64.AddWithCarry64 (BitVec.ofNat 64 (8 * (k.val + 1))) 18446744073709551503#64 true).2 =
        decide (k.val + 1 < 14) := by decide +kernel
  have branch := bound i
  have curr : s.regs.regs 10#5 = BitVec.ofNat 64 (8 * i.val) := index
  have write : s.mem.canWrite (s.regs.regs 21#5 + BitVec.ofNat 64 (8 * i.val)) 8 = true := grant
  have succ : BitVec.ofNat 64 (8 * i.val) + 8#64 = BitVec.ofNat 64 (8 * (i.val + 1)) := by
    rw [Nat.mul_succ, BitVec.ofNat_add]
  by_cases last : i.val + 1 = 14 <;>
    simp (config := {decide := true}) [clearWord, decodedEvents, clearEvents, instructionObservation, dataAccesses,
      Arm64.execInstWithSvc, Arm64.execStr, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.evalAddrMode, Arm64.extendVal,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg,
      Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      Arm64.State.setMem, Arm64.State.setPC, Arm64.State.setPState, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Memory.writeSized, curr, write, addWithCarry64_add, succ, branch, last,
      show (i.val + 1 < 14) ↔ i.val + 1 ≠ 14 by have := i.isLt; omega, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem clearPrefix_trace_at {image : List (Array UInt8)} {base : Word} {s t : Arm64.State}
    (checked : checkStraightLine (routineImage image) 112 clearWord = true)
    (pcS : s.pc = base + 112#64) (pcT : t.pc = base + 112#64)
    (textS : (routineImage image base).CodeLoaded s.mem) (textT : (routineImage image base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (zeroS : s.readReg64 .x10 = 0#64) (zeroT : t.readReg64 .x10 = 0#64)
    (writeS : ∀ i : Fin 14, s.mem.canWrite (s.readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writeT : ∀ i : Fin 14, t.mem.canWrite (t.readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (sp : s.sp = t.sp) (buf : s.readReg64 .x21 = t.readReg64 .x21) :
    ∀ n ≤ 14, ∃ es, LinkedReplay s es (clearPrefix s n) ∧ LinkedReplay t es (clearPrefix t n) ∧ es.length = n * 4 := by
  intro n bound
  induction n with
  | zero => exact ⟨[], .nil _ liveS, .nil _ liveT, rfl⟩
  | succ n ih =>
    let i : Fin 14 := ⟨n, by omega⟩
    let a := clearPrefix s n
    let b := clearPrefix t n
    have va := clearPrefix_effect s zeroS writeS n (by omega)
    have vb := clearPrefix_effect t zeroT writeT n (by omega)
    have wa : a.mem.canWrite (a.readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
      rw [show a.mem = _ from va.memory, show a.readReg64 .x21 = _ from va.buffer, writeWords_canWrite]
      exact writeS i
    have wb : b.mem.canWrite (b.readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
      rw [show b.mem = _ from vb.memory, show b.readReg64 .x21 = _ from vb.buffer, writeWords_canWrite]
      exact writeT i
    have aa := clearWord_effect a i va.index wa
    have bb := clearWord_effect b i vb.index wb
    have posA : a.pc = base + 112#64 := by
      rw [show a.pc = _ from va.cursor, if_neg (by omega), BitVec.add_zero, pcS]
    have posB : b.pc = base + 112#64 := by
      rw [show b.pc = _ from vb.cursor, if_neg (by omega), BitVec.add_zero, pcT]
    obtain ⟨_, prefixS, prefixT, prior⟩ := ih (by omega)
    have check := checked
    obtain ⟨_, stepS⟩ := fragment_replay check posA (prefixS.keepsCode textS)
      (aa.status.trans (va.status.trans liveS))
    obtain ⟨_, stepT⟩ := fragment_replay check posB (prefixT.keepsCode textT)
      (bb.status.trans (vb.status.trans liveT))
    have obs : decodedEvents clearWord a = decodedEvents clearWord b := by
      rw [clearObserved a i va.index wa, clearObserved b i vb.index wb, posA, posB,
        show a.sp = _ from va.stack, show b.sp = _ from vb.stack, sp,
        show a.readReg64 .x21 = _ from va.buffer, show b.readReg64 .x21 = _ from vb.buffer, buf]
    have same := stepS.decoded_events.trans (obs.trans stepT.decoded_events.symm)
    have forms := clearLinkedForms (checkStraightLine_permitted check)
    refine ⟨_, prefixS.append (LinkedReplay.from stepS forms),
      prefixT.append (same.symm ▸ LinkedReplay.from stepT forms), ?_⟩
    rw [List.length_append, prior, stepS.event_count]
    change n * 4 + 4 = (n + 1) * 4
    omega

end Crypto.SHA512OneShot.ARM64
