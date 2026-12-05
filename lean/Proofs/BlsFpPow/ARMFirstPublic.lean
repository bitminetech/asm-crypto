import Proofs.BlsFpPow.ARMRoundEntry
import Proofs.BlsFpPow.ARMDigitProductPublic
import Proofs.BlsFpPow.ARMCopyPublic
import Proofs.BlsFpPow.ARMLatchPublic

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem initial_digit_paired {base : Word} {c d : Invocation base} {s t : State} (a : Scanned c s) (b : Scanned d t)
    (i : Fin 16) (indexS : s.readReg64 .x22 = BitVec.ofNat 64 i.val) (indexT : t.readReg64 .x22 = BitVec.ofNat 64 i.val)
    (pcS : s.pc = base + 224#64) (pcT : t.pc = base + 224#64)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (stack : c.cpu.sp = d.cpu.sp) :
    ∃ events, events.length = 12 ∧ LinkedExecution (imageAt base) s events (initialCopied s) ∧
      LinkedExecution (imageAt base) t events (initialCopied t) := by
  let midS := runDecoded selectIndex s
  let midT := runDecoded selectIndex t
  let readyS := initialPrepared s
  let readyT := initialPrepared t
  have fieldsS := select_index s i.val indexS
  have fieldsT := select_index t i.val indexT
  have ptrS := copy_pointers midS (tableOffset i.val) fieldsS.offset
  have ptrT := copy_pointers midT (tableOffset i.val) fieldsT.offset
  have sp := a.frame.working.stack.trans ((congrArg (· - 912#64) stack).trans b.frame.working.stack.symm)
  have bytes : Checked 224 selectIndex := by decide +kernel
  obtain ⟨startEvents, stepS, headS⟩ := wrapper_fragment bytes pcS codeS (fieldsS.status.trans a.frame.active)
  obtain ⟨_, stepT, headT⟩ := wrapper_fragment bytes pcT codeT (fieldsT.status.trans b.frame.active)
  have first := stepS.decoded_events.trans ((select_index_trace (pcS.trans pcT.symm) sp).trans stepT.decoded_events.symm)
  have midPCs : midS.pc = base + BitVec.ofNat 64 236 := by
    change (runDecoded selectIndex s).pc = _
    rw [fieldsS.pc, pcS, BitVec.add_assoc]; rfl
  have midPCt : midT.pc = base + BitVec.ofNat 64 236 := by
    change (runDecoded selectIndex t).pc = _
    rw [fieldsT.pc, pcT, BitVec.add_assoc]; rfl
  have midStack := fieldsS.stack.trans (sp.trans fieldsT.stack.symm)
  have known : PublicRegisters [9#5] midS midT := by
    refine ⟨midPCs.trans midPCt.symm, midStack, ?_⟩
    intro r member
    simp only [List.mem_singleton] at member
    subst r
    exact fieldsS.offset.trans fieldsT.offset.symm
  have prepareBytes : Checked 236 copyPointers := by decide +kernel
  have readyLiveS : readyS.status = .Running := ptrS.status.trans (fieldsS.status.trans a.frame.active)
  have readyLiveT : readyT.status = .Running := ptrT.status.trans (fieldsT.status.trans b.frame.active)
  obtain ⟨middleEvents, replayS, prepS⟩ := wrapper_fragment prepareBytes midPCs (headS.keeps_code codeS) readyLiveS
  obtain ⟨_, replayT, prepT⟩ := wrapper_fragment prepareBytes midPCt (headT.keeps_code codeT) readyLiveT
  have second := (replay_public replayS replayT known (by intro h; contradiction) (by decide +kernel)).1
  have prepPCs : readyS.pc = base + BitVec.ofNat 64 CopySite.topDigit.offset := by
    refine ptrS.pc.trans ?_
    rw [midPCs, BitVec.add_assoc]; rfl
  have prepPCt : readyT.pc = base + BitVec.ofNat 64 CopySite.topDigit.offset := by
    refine ptrT.pc.trans ?_
    rw [midPCt, BitVec.add_assoc]; rfl
  obtain ⟨grantsS, dstS, srcS⟩ := initial_copy c a i indexS
  obtain ⟨grantsT, dstT, srcT⟩ := initial_copy d b i indexT
  have sameSlot (j : Slot) : (slot c.cpu j).base = (slot d.cpu j).base := by
    rw [slot_base, slot_base]
    exact congrArg (fun sp : Word => sp - 912#64 + BitVec.ofNat 64 (48 * j.val)) stack
  have rightsT : CopyAccess readyT (slot c.cpu 0).base (slot c.cpu (tableSlot i)).base := by rwa [sameSlot, sameSlot]
  have bodyS := headS.append prepS
  have bodyT := headT.append prepT
  obtain ⟨copyEvents, copyCount, copyS, copyT⟩ := CopySite.topDigit.paired prepPCs prepPCt (bodyS.keeps_code codeS)
    (bodyT.keeps_code codeT) readyLiveS readyLiveT (ptrS.stack.trans (midStack.trans ptrT.stack.symm))
    grantsS rightsT dstS (dstT.trans (sameSlot 0).symm) srcS (srcT.trans (sameSlot (tableSlot i)).symm)
  have frontT := first.symm ▸ (headT.append (second.symm ▸ prepT))
  refine ⟨(startEvents ++ middleEvents) ++ copyEvents, ?_, bodyS.append copyS, frontT.append copyT⟩
  rw [List.length_append, List.length_append, stepS.event_count, replayS.event_count, copyCount]
  rfl

set_option maxRecDepth 18000 in
theorem initial_accumulator_paired {base : Word} {c d : Invocation base} {s t : State} (a : Scanned c s) (b : Scanned d t)
    (sharedExponent : c.exponentWords.value = d.exponentWords.value)
    (nonzero : rounds c.exponentWords.value 96 ≠ 0)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (stack : c.cpu.sp = d.cpu.sp) :
    let n := rounds c.exponentWords.value 96 - 1
    let v := digit c.exponentWords.value n
    ∃ outS outT events, events.length = 14 ∧
      LinkedExecution (imageAt base) s events outS ∧ LinkedExecution (imageAt base) t events outT ∧
      RoundEntry c outS n v ∧ RoundEntry d outT n v := by
  let n := rounds c.exponentWords.value 96 - 1
  let v := digit c.exponentWords.value n
  have fits : n < 96 := by have := rounds_le c.exponentWords.value 96; unfold n; omega
  let i : Fin 96 := ⟨n, fits⟩
  let chosen : Fin 16 := ⟨v, digit_bound _ _⟩
  obtain ⟨_, scanS⟩ := a.scan
  obtain ⟨_, scanT⟩ := b.scan
  rw [← sharedExponent] at scanT
  have pcS : s.pc = base + 224#64 := by simpa only [nonzero, if_false] using scanS.pc
  have pcT : t.pc = base + 224#64 := by simpa only [nonzero, if_false] using scanT.pc
  have digitS : s.readReg64 .x22 = BitVec.ofNat 64 chosen.val := scanS.digit nonzero
  have digitT : t.readReg64 .x22 = BitVec.ofNat 64 chosen.val := scanT.digit nonzero
  obtain ⟨first, countFirst, headS, headT⟩ := initial_digit_paired a b chosen digitS digitT pcS pcT codeS codeT stack
  obtain ⟨_, _, valS, atS, ixS⟩ := copy_initial_digit_exact c a chosen digitS pcS codeS
  obtain ⟨_, _, valT, atT, ixT⟩ := copy_initial_digit_exact d b chosen digitT pcT codeT
  have indexS := ixS.trans (scanS.index nonzero)
  have indexT := ixT.trans (scanT.index nonzero)
  have resultS := first_latched (i := i) valS atS indexS
  have resultT := first_latched (i := i) valT atT indexT
  have sp := valS.frame.working.stack.trans ((congrArg (· - 912#64) stack).trans valT.frame.working.stack.symm)
  obtain ⟨last, countLast, tailS, tailT⟩ := LatchSite.first.paired atS atT (headS.keeps_code codeS) (headT.keeps_code codeT)
    resultS.accum.frame.active resultT.accum.frame.active sp (indexS.trans indexT.symm)
  refine ⟨_, _, first ++ last, ?_, headS.append tailS, headT.append tailT, resultS, resultT⟩
  rw [List.length_append, countFirst, countLast]

end Crypto.BlsFpPow.ARM64
