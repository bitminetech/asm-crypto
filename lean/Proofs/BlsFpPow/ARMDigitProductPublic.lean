import Proofs.BlsFpPow.ARMDigitProduct
import Proofs.BlsFpPow.ARMProductPublic

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

private def addressStep (pc sp : Word) : InstructionObservation := ⟨pc, pc + 4#64, sp, sp, []⟩

private theorem select_index_observes (s : State) : decodedEvents selectIndex s =
    [addressStep s.pc s.sp, addressStep (s.pc + 4#64) s.sp, addressStep (s.pc + 8#64) s.sp] := by
  simp (config := {decide := true}) [selectIndex, addressStep, decodedEvents, instructionObservation, dataAccesses,
    Crypto.X25519.Mul.ARM64.movz, Crypto.Poly1305.ARM64.addImm, execInstWithSvc, execMoveWide, execDataProc3,
    execAddSubImm, evalAddSub, State.advancePC, State.setPC, State.readReg, State.writeReg, State.writeReg64,
    addWithCarry64_add, BitVec.add_assoc]

theorem select_index_trace {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents selectIndex s = decodedEvents selectIndex t := by
  rw [select_index_observes, select_index_observes, pc, sp]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5500000 in
private theorem digit_setup_paired {base : Word} {s t : State} (i : Fin 16)
    (indexS : s.readReg64 .x22 = BitVec.ofNat 64 i.val) (indexT : t.readReg64 .x22 = BitVec.ofNat 64 i.val)
    (pcS : s.pc = base + 368#64) (pcT : t.pc = base + 368#64)
    (imageS : (imageAt base .wrapper).CodeLoaded s.mem) (imageT : (imageAt base .wrapper).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp) :
    ∃ events, events.length = 6 ∧ LinkedExecution (imageAt base) s events (digitArguments s) ∧
      LinkedExecution (imageAt base) t events (digitArguments t) ∧
      (digitArguments s).pc = base + 392#64 ∧ (digitArguments t).pc = base + 392#64 ∧
      (digitArguments s).status = .Running ∧ (digitArguments t).status = .Running := by
  let midS := runDecoded selectIndex s
  let midT := runDecoded selectIndex t
  have effectS := select_index s i.val indexS
  have effectT := select_index t i.val indexT
  have readyS := multiply_pointers midS (tableOffset i.val) effectS.offset
  have readyT := multiply_pointers midT (tableOffset i.val) effectT.offset
  have firstBytes : Checked 368 selectIndex := by decide +kernel
  obtain ⟨head, firstS, startS⟩ := wrapper_fragment firstBytes pcS imageS (effectS.status.trans liveS)
  obtain ⟨_, firstT, startT⟩ := wrapper_fragment firstBytes pcT imageT (effectT.status.trans liveT)
  have portion := select_index_trace (pcS.trans pcT.symm) sp
  have first := firstS.decoded_events.trans (portion.trans firstT.decoded_events.symm)
  have midPCs : midS.pc = base + BitVec.ofNat 64 380 := by
    change (runDecoded selectIndex s).pc = _
    rw [effectS.pc, pcS, BitVec.add_assoc]; rfl
  have midPCt : midT.pc = base + BitVec.ofNat 64 380 := by
    change (runDecoded selectIndex t).pc = _
    rw [effectT.pc, pcT, BitVec.add_assoc]; rfl
  have atCallS := readyS.live.trans (effectS.status.trans liveS)
  have atCallT := readyT.live.trans (effectT.status.trans liveT)
  have restBytes : Checked 380 multiplyPointers := by decide +kernel
  obtain ⟨tail, prepS, restS⟩ := wrapper_fragment restBytes midPCs (startS.keeps_code imageS) atCallS
  obtain ⟨_, prepT, restT⟩ := wrapper_fragment restBytes midPCt (startT.keeps_code imageT) atCallT
  have cursors : PublicRegisters [9#5] midS midT := by
    refine ⟨midPCs.trans midPCt.symm, effectS.stack.trans (sp.trans effectT.stack.symm), ?_⟩
    intro r member
    simp only [List.mem_singleton] at member
    subst r
    exact effectS.offset.trans effectT.offset.symm
  have rest := (replay_public prepS prepT cursors (by intro impossible; contradiction) (by decide +kernel)).1
  have continuationS : (digitArguments s).pc = base + 392#64 := by
    refine readyS.pc.trans ?_
    rw [midPCs, BitVec.add_assoc]
    rfl
  have continuationT : (digitArguments t).pc = base + 392#64 := by
    refine readyT.pc.trans ?_
    rw [midPCt, BitVec.add_assoc]
    rfl
  have pairedStart := first.symm ▸ startT
  have pairedRest := rest.symm ▸ restT
  refine ⟨head ++ tail, ?_, startS.append restS, pairedStart.append pairedRest, continuationS, continuationT, atCallS, atCallT⟩
  rw [List.length_append, firstS.event_count, prepS.event_count]
  rfl

set_option maxRecDepth 18000 in
theorem digit_product_paired {base : Word} {c d : Invocation base} {s t : State} {n : Nat}
    (a : Accumulator c s n) (b : Accumulator d t n) (i : Fin 16)
    (digitS : s.readReg64 .x22 = BitVec.ofNat 64 i.val) (digitT : t.readReg64 .x22 = BitVec.ofNat 64 i.val)
    (pcS : s.pc = base + 368#64) (pcT : t.pc = base + 368#64)
    (imageS : (imageAt base .wrapper).CodeLoaded s.mem) (imageT : (imageAt base .wrapper).CodeLoaded t.mem)
    (mulS : (imageAt base .product).CodeLoaded s.mem) (mulT : (imageAt base .product).CodeLoaded t.mem)
    (stack : c.cpu.sp = d.cpu.sp) :
    ∃ events, events.length = 458 ∧ LinkedExecution (imageAt base) s events (digitProductState s) ∧
      LinkedExecution (imageAt base) t events (digitProductState t) := by
  have sameSP := a.frame.working.stack.trans ((congrArg (· - 912#64) stack).trans b.frame.working.stack.symm)
  obtain ⟨head, headCount, headS, headT, atCallS, atCallT, activeS, activeT⟩ :=
    digit_setup_paired i digitS digitT pcS pcT imageS imageT a.frame.active b.frame.active sameSP
  have argsS := digit_slot_operation c a i digitS
  have argsT := digit_slot_operation d b i digitT
  obtain ⟨tail, tailCount, childS, childT⟩ := MulSite.product.paired atCallS atCallT (headS.keeps_code imageS) (headT.keeps_code imageT)
    (headS.keeps_code mulS) (headT.keeps_code mulT) activeS activeT (argsS.child c .product atCallS)
    (argsT.child d .product atCallT) (ProductPublic.for_slots argsS argsT stack)
  refine ⟨head ++ tail, ?_, headS.append childS, headT.append childT⟩
  rw [List.length_append, headCount, tailCount]

end Crypto.BlsFpPow.ARM64
