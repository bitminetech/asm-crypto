import Proofs.BlsFpPow.ARMStandardTopCopyExact
import Proofs.BlsFpPow.ARMStandardCopyPublic
import Proofs.BlsFpPow.ARMDigitProductPublic

namespace Crypto.BlsFpPow.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.BlsFpPow.ARM64 (copy48 CopyAccess selectIndex select_index select_index_trace copyPointers copy_pointers tableOffset)
open Crypto.BlsG1Neg.ARM64 (pairEventsSeries)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem top_body_paired {base dst src : Word} {s t : State}
    (pcS : s.pc = base + 248#64) (pcT : t.pc = base + 248#64)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp)
    (left : CopyAccess s dst src) (right : CopyAccess t dst src)
    (toS : pairTarget s = dst) (toT : pairTarget t = dst)
    (fromS : pairSource s = src) (fromT : pairSource t = src) :
    ∃ events, events.length = 6 ∧ LinkedExecution (imageAt base) s events (runDecoded copy48 s) ∧
      LinkedExecution (imageAt base) t events (runDecoded copy48 t) := by
  have effectS := left.effect toS fromS
  have effectT := right.effect toT fromT
  obtain ⟨_, replayS, pathS⟩ := wrapper_fragment top_copy_bytes pcS codeS (effectS.live.trans liveS)
  obtain ⟨_, replayT, pathT⟩ := wrapper_fragment top_copy_bytes pcT codeT (effectT.live.trans liveT)
  have eq := replayS.decoded_events.trans ((copy_observations left toS fromS).trans
    ((congrArg₂ (fun pc stack => pairEventsSeries 3 pc stack src dst) (pcS.trans pcT.symm) sp).trans
      ((copy_observations right toT fromT).symm.trans replayT.decoded_events.symm)))
  exact ⟨_, replayS.event_count, pathS, eq.symm ▸ pathT⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem top_access {base : Word} (c : Invocation base) {s : State} (i : Fin 16)
    (index : s.readReg64 .x22 = BitVec.ofNat 64 i.val) (work : WorkingMemory c s) :
    let prepared := runDecoded topPointers s
    CopyAccess prepared (slot c.cpu 0).base (slot c.cpu (tableSlot i)).base ∧
      pairTarget prepared = (slot c.cpu 0).base ∧ pairSource prepared = (slot c.cpu (tableSlot i)).base := by
  let selected := runDecoded selectIndex s
  let prepared := runDecoded copyPointers selected
  have sel := select_index s i.val index
  have ptr := copy_pointers selected (tableOffset i.val) sel.offset
  have ptrMem : prepared.mem = s.mem := ptr.memory.trans sel.memory
  have ptrStack : prepared.sp = s.sp := ptr.stack.trans sel.stack
  have pwork := work.move ptrMem ptrStack
  have source : pairSource prepared = (slot c.cpu (tableSlot i)).base := by
    rw [ptr.source, sel.stack, work.stack, slot_table]; rfl
  have destination : pairTarget prepared = (slot c.cpu 0).base := by
    rw [ptr.target, sel.stack, slot_base, work.stack]; simp
  have separate : (slot c.cpu 0).Disjoint (slot c.cpu (tableSlot i)) :=
    slot_separated c (by change 0 < i.val + 1; omega)
  have grants : CopyAccess prepared (slot c.cpu 0).base (slot c.cpu (tableSlot i)).base := by
    refine ⟨slot_valid c 0, slot_valid c (tableSlot i), .inr separate, ?_, ?_⟩
    · intro k
      exact pwork.stackRead _ (slot_valid c (tableSlot i)) (fun _ => slot_in_stack c (tableSlot i)) _ (by change _ ≤ 48; have := k.isLt; omega)
    · intro k
      exact pwork.stackWrite _ (slot_valid c 0) (fun _ => slot_in_stack c 0) _ (by change _ ≤ 48; have := k.isLt; omega)
  simpa only [topPointers, run_append, selected, prepared] using And.intro grants (And.intro destination source)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem top_copy_paired {base : Word} {c d : Invocation base} {s t : State} (i : Fin 16)
    (indexS : s.readReg64 .x22 = BitVec.ofNat 64 i.val) (indexT : t.readReg64 .x22 = BitVec.ofNat 64 i.val)
    (workS : WorkingMemory c s) (workT : WorkingMemory d t) (liveS : s.status = .Running) (liveT : t.status = .Running)
    (pcS : s.pc = base + 224#64) (pcT : t.pc = base + 224#64)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (stack : c.cpu.sp = d.cpu.sp) :
    ∃ events, events.length = 12 ∧ LinkedExecution (imageAt base) s events (topResult s) ∧
      LinkedExecution (imageAt base) t events (topResult t) := by
  let midS := runDecoded selectIndex s
  let midT := runDecoded selectIndex t
  let readyS := runDecoded topPointers s
  let readyT := runDecoded topPointers t
  have fieldsS := select_index s i.val indexS
  have fieldsT := select_index t i.val indexT
  have ptrS := copy_pointers midS (tableOffset i.val) fieldsS.offset
  have ptrT := copy_pointers midT (tableOffset i.val) fieldsT.offset
  have readyEqS : readyS = runDecoded copyPointers midS := by simp only [readyS, topPointers, run_append, midS]
  have readyEqT : readyT = runDecoded copyPointers midT := by simp only [readyT, topPointers, run_append, midT]
  have sp := workS.stack.trans ((congrArg (· - 912#64) stack).trans workT.stack.symm)
  have bytes : Checked 224 selectIndex := by decide +kernel
  obtain ⟨early, stepS, headS⟩ := wrapper_fragment bytes pcS codeS (fieldsS.status.trans liveS)
  obtain ⟨earlyT, stepT, headT⟩ := wrapper_fragment bytes pcT codeT (fieldsT.status.trans liveT)
  have first := stepS.decoded_events.trans ((select_index_trace (pcS.trans pcT.symm) sp).trans stepT.decoded_events.symm)
  have midPCs : midS.pc = base + 236#64 := by rw [fieldsS.pc, pcS, BitVec.add_assoc]; rfl
  have midPCt : midT.pc = base + 236#64 := by rw [fieldsT.pc, pcT, BitVec.add_assoc]; rfl
  have midStack := fieldsS.stack.trans (sp.trans fieldsT.stack.symm)
  have known : PublicRegisters [9#5] midS midT := by
    refine ⟨midPCs.trans midPCt.symm, midStack, ?_⟩
    intro r member
    simp only [List.mem_singleton] at member
    subst r
    exact fieldsS.offset.trans fieldsT.offset.symm
  have prepBytes : Checked 236 copyPointers := by decide +kernel
  have activeS : readyS.status = .Running := by rw [readyEqS]; exact ptrS.status.trans (fieldsS.status.trans liveS)
  have activeT : readyT.status = .Running := by rw [readyEqT]; exact ptrT.status.trans (fieldsT.status.trans liveT)
  obtain ⟨middle, replayS, prepS⟩ := wrapper_fragment prepBytes midPCs (headS.keeps_code codeS) (readyEqS ▸ activeS)
  obtain ⟨middleT, replayT, prepT⟩ := wrapper_fragment prepBytes midPCt (headT.keeps_code codeT) (readyEqT ▸ activeT)
  have second := (replay_public replayS replayT known (by intro h; contradiction) (by decide +kernel)).1
  have prepPCs : readyS.pc = base + 248#64 := by rw [readyEqS, ptrS.pc, midPCs]; bv_omega
  have prepPCt : readyT.pc = base + 248#64 := by rw [readyEqT, ptrT.pc, midPCt]; bv_omega
  have rightsS := top_access c i indexS workS
  have rightsT := top_access d i indexT workT
  have sameSlot (j : Slot) : (slot c.cpu j).base = (slot d.cpu j).base := by
    rw [slot_base, slot_base]
    exact congrArg (fun sp : Word => sp - 912#64 + BitVec.ofNat 64 (48 * j.val)) stack
  have rightsTshared : CopyAccess readyT (slot c.cpu 0).base (slot c.cpu (tableSlot i)).base := by
    rw [sameSlot 0, sameSlot (tableSlot i)]; exact rightsT.1
  have bodyS : LinkedExecution (imageAt base) s (early ++ middle) readyS := by rw [readyEqS]; exact headS.append prepS
  have bodyT : LinkedExecution (imageAt base) t (early ++ middle) readyT := by
    rw [readyEqT, first, second]; exact headT.append prepT
  have prepStack : readyS.sp = readyT.sp := by rw [readyEqS, readyEqT, ptrS.stack, ptrT.stack]; exact midStack
  obtain ⟨last, count, copyS, copyT⟩ := top_body_paired prepPCs prepPCt (bodyS.keeps_code codeS)
    (bodyT.keeps_code codeT) activeS activeT prepStack rightsS.1 rightsTshared rightsS.2.1
    (rightsT.2.1.trans (sameSlot 0).symm) rightsS.2.2 (rightsT.2.2.trans (sameSlot (tableSlot i)).symm)
  refine ⟨(early ++ middle) ++ last, ?_, bodyS.append copyS, bodyT.append copyT⟩
  rw [List.length_append, List.length_append, stepS.event_count, replayS.event_count, count]
  rfl

end Crypto.BlsFpPow.ARM64.Standard
