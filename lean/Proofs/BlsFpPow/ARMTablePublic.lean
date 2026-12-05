import Proofs.BlsFpPow.ARMPrecompute
import Proofs.BlsFpPow.ARMProductPublic

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)

private theorem step_public {s t : State} {i : Fin 16} (left : TablePosition s i.val) (right : TablePosition t i.val)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) : PublicRegisters [22#5, 23#5] s t := by
  refine ⟨pc, sp, ?_⟩
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact left.index.trans right.index.symm
  · exact left.cursor.trans ((congrArg (fun stack => tableAt stack i.val) sp).trans right.cursor.symm)

set_option maxRecDepth 16000 in
private theorem called_position {s : State} {i : Fin 16} (position : TablePosition s i.val)
    {value : Crypto.BlsFpNeg.Words}
    (result : ProductResult (runDecoded tableArgs s) (MulSite.precompute.result (runDecoded tableArgs s)) value)
    (stack : (runDecoded tableArgs s).sp = s.sp) :
    TablePosition (MulSite.precompute.result (runDecoded tableArgs s)) i.val := by
  have prepared := prepare_keeps s
  refine ⟨result.digit.trans ((prepared.regs 22#5 (by decide)).trans position.index), ?_⟩
  rw [result.stack, stack]
  exact result.cursor.trans ((prepared.regs 23#5 (by decide)).trans position.cursor)

set_option maxRecDepth 19000 in
set_option maxHeartbeats 7000000 in
theorem table_step_paired {base : Word} {c d : Invocation base} {s t : State} (i : Fin 16) (starts : 2 ≤ i.val)
    (left : TableAt c s i.val) (right : TableAt d t i.val)
    (wrapperS : (imageAt base .wrapper).CodeLoaded s.mem) (wrapperT : (imageAt base .wrapper).CodeLoaded t.mem)
    (mulS : (imageAt base .product).CodeLoaded s.mem) (mulT : (imageAt base .product).CodeLoaded t.mem)
    (stack : c.cpu.sp = d.cpu.sp) :
    ∃ events, events.length = 459 ∧
      LinkedExecution (imageAt base) s events (tableStep s) ∧ LinkedExecution (imageAt base) t events (tableStep t) := by
  let setupS := runDecoded tableArgs s
  let setupT := runDecoded tableArgs t
  let doneS := MulSite.precompute.result setupS
  let doneT := MulSite.precompute.result setupT
  have sp := left.frame.working.stack.trans ((congrArg (· - 912#64) stack).trans right.frame.working.stack.symm)
  have pcS : s.pc = base + BitVec.ofNat 64 116 := by simpa only [if_pos i.isLt] using left.pc
  have pcT : t.pc = base + BitVec.ofNat 64 116 := by simpa only [if_pos i.isLt] using right.pc
  have fieldsS := prepare_table s i.val (by omega) left.index.cursor
  have fieldsT := prepare_table t i.val (by omega) right.index.cursor
  have liveS := fieldsS.live.trans left.frame.active
  have liveT := fieldsT.live.trans right.frame.active
  have bytes : Checked 116 tableArgs := by decide +kernel
  obtain ⟨first, earlyS, headS⟩ := wrapper_fragment bytes pcS wrapperS liveS
  obtain ⟨_, earlyT, headT⟩ := wrapper_fragment bytes pcT wrapperT liveT
  have onlyCursor := (step_public left.index right.index (pcS.trans pcT.symm) sp).restrict
    (selected := [23#5]) (by decide +kernel)
  have headTrace := (replay_public earlyS earlyT onlyCursor (by intro impossible; contradiction) (by decide +kernel)).1
  have callS : setupS.pc = base + BitVec.ofNat 64 MulSite.precompute.offset := by
    change (runDecoded tableArgs s).pc = _
    rw [fieldsS.pc, pcS, BitVec.add_assoc]; rfl
  have callT : setupT.pc = base + BitVec.ofNat 64 MulSite.precompute.offset := by
    change (runDecoded tableArgs t).pc = _
    rw [fieldsT.pc, pcT, BitVec.add_assoc]; rfl
  have argsS := precompute_operands c i starts left
  have argsT := precompute_operands d i starts right
  have codeS := headS.keeps_code wrapperS
  have codeT := headT.keeps_code wrapperT
  have childS := headS.keeps_code mulS
  have childT := headT.keeps_code mulT
  obtain ⟨middle, middleCount, midS, midT⟩ := MulSite.precompute.paired callS callT codeS codeT childS childT liveS liveT
    (argsS.child c .precompute callS) (argsT.child d .precompute callT) (ProductPublic.for_slots argsS argsT stack)
  obtain ⟨_, _, _, resS⟩ := execute_product c .precompute argsS callS liveS codeS childS
  obtain ⟨_, _, _, resT⟩ := execute_product d .precompute argsT callT liveT codeT childT
  have returnedS : doneS.pc = base + BitVec.ofNat 64 132 := by
    change (MulSite.precompute.result (runDecoded tableArgs s)).pc = _
    rw [resS.native.pc, callS, BitVec.add_assoc]; rfl
  have returnedT : doneT.pc = base + BitVec.ofNat 64 132 := by
    change (MulSite.precompute.result (runDecoded tableArgs t)).pc = _
    rw [resT.native.pc, callT, BitVec.add_assoc]; rfl
  have positionsS := called_position left.index resS.native fieldsS.stack
  have positionsT := called_position right.index resT.native fieldsT.stack
  have returnStack := resS.native.stack.trans (fieldsS.stack.trans (sp.trans (fieldsT.stack.symm.trans resT.native.stack.symm)))
  have publicLatch := step_public positionsS positionsT (returnedS.trans returnedT.symm) returnStack
  have latchBytes : Checked 132 tableUpdate := by decide +kernel
  have frontS := headS.append midS
  have frontT := headT.append midT
  obtain ⟨last, decodeS, tailS⟩ := wrapper_fragment latchBytes returnedS (frontS.keeps_code wrapperS)
    ((move_table doneS i positionsS).status.trans (resS.native.status.trans liveS))
  obtain ⟨_, decodeT, tailT⟩ := wrapper_fragment latchBytes returnedT (frontT.keeps_code wrapperT)
    ((move_table doneT i positionsT).status.trans (resT.native.status.trans liveT))
  have tailTrace := (replay_public decodeS decodeT publicLatch (by intro impossible; contradiction) (by decide +kernel)).1
  have pairedT := headTrace.symm ▸ frontT.append (tailTrace.symm ▸ tailT)
  refine ⟨(first ++ middle) ++ last, ?_, frontS.append tailS, pairedT⟩
  rw [List.length_append, List.length_append, earlyS.event_count, middleCount, decodeS.event_count]
  rfl

set_option maxRecDepth 17000 in
theorem table_loop_paired {base : Word} {c d : Invocation base} {s t : State} (left : Nat) (fits : left ≤ 14)
    (a : TableAt c s (16 - left)) (b : TableAt d t (16 - left))
    (imageS : (imageAt base .wrapper).CodeLoaded s.mem) (imageT : (imageAt base .wrapper).CodeLoaded t.mem)
    (mulS : (imageAt base .product).CodeLoaded s.mem) (mulT : (imageAt base .product).CodeLoaded t.mem)
    (stack : c.cpu.sp = d.cpu.sp) :
    ∃ outS outT events, events.length = 459 * left ∧
      LinkedExecution (imageAt base) s events outS ∧ LinkedExecution (imageAt base) t events outT ∧
      TableAt c outS 16 ∧ TableAt d outT 16 := by
  induction left generalizing s t with
  | zero => exact ⟨s, t, [], by decide, .nil _ a.frame.active, .nil _ b.frame.active, a, b⟩
  | succ left ih =>
    let i : Fin 16 := ⟨16 - (left + 1), by omega⟩
    have starts : 2 ≤ i.val := by change 2 ≤ 16 - (left + 1); omega
    obtain ⟨first, firstCount, beforeS, beforeT⟩ := table_step_paired i starts a b imageS imageT mulS mulT stack
    obtain ⟨_, _, stepS⟩ := precompute_step_exact c i starts a imageS mulS
    obtain ⟨_, _, stepT⟩ := precompute_step_exact d i starts b imageT mulT
    have count : i.val + 1 = 16 - left := by change 16 - (left + 1) + 1 = _; omega
    rw [count] at stepS stepT
    obtain ⟨outS, outT, rest, restCount, afterS, afterT, finalS, finalT⟩ := ih (by omega) stepS stepT
      (beforeS.keeps_code imageS) (beforeT.keeps_code imageT) (beforeS.keeps_code mulS) (beforeT.keeps_code mulT)
    refine ⟨outS, outT, first ++ rest, ?_, beforeS.append afterS, beforeT.append afterT, finalS, finalT⟩
    rw [List.length_append, firstCount, restCount]
    omega

end Crypto.BlsFpPow.ARM64
