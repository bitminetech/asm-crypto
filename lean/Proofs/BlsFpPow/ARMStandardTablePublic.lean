import Proofs.BlsFpPow.ARMStandardTableStepExact
import Proofs.BlsFpPow.ARMStandardProductPublic

namespace Crypto.BlsFpPow.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.ARM64 (tableInput)
open Crypto.BlsFpPow.ARM64 (tableAt TablePosition tableUpdate move_table)
open Crypto.Kzg.FrInverse.ARM64 (sibling_disjoint)
open EthLib.Cryptography.Bls (Fp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table_inputs {base : Word} (c : Invocation base) {s : State} (i : Fin 16) (starts : 2 ≤ i.val)
    (work : WorkingMemory c s) (live : s.status = .Running) (pc : s.pc = base + 116#64)
    (cursor : s.readReg64 .x23 = tableAt s.sp i.val) (a : Fp)
    (first : (readWords s.mem (slot c.cpu (tableSlot 1)).base).value = powerValue a 1) :
    let prepared := runDecoded tableArguments s
    prepared.pc = base + BitVec.ofNat 64 MulSite.precompute.offset ∧ prepared.status = .Running ∧
      SlotOperation c prepared (tableSlot i) (tableSlot ⟨i.val - 1, by have := i.isLt; omega⟩) (tableSlot 1) := by
  let previousSlot : Fin 16 := ⟨i.val - 1, by have := i.isLt; omega⟩
  let prepared := runDecoded tableArguments s
  have args := prepare_table s i.val (by omega) cursor
  have livePrepared : prepared.status = .Running := args.live.trans live
  have memory : prepared.mem = s.mem := args.memory
  have stack : prepared.sp = s.sp := args.stack
  have prepWork : WorkingMemory c prepared := work.move memory stack
  have dst : tableAt s.sp i.val = (slot c.cpu (tableSlot i)).base := by
    rw [slot_table, work.stack]
  have fst : tableAt s.sp (i.val - 1) = (slot c.cpu (tableSlot previousSlot)).base := by
    rw [slot_table, work.stack]
  have snd : tableAt s.sp 1 = (slot c.cpu (tableSlot 1)).base := by
    rw [slot_table, work.stack]
    rfl
  have reduced : (tableInput prepared.mem (slot c.cpu (tableSlot 1)).base).value < Crypto.BlsFpNeg.modulus := by
    rw [memory]
    change (readWords s.mem (slot c.cpu (tableSlot 1)).base).value < _
    rw [first]
    exact (Fp.powNat a 1).lt
  have apartPrev : (slot c.cpu (tableSlot i)).Disjoint (slot c.cpu (tableSlot previousSlot)) :=
    sibling_disjoint (slot_separated c (by change i.val - 1 + 1 < i.val + 1; omega))
  have apartFirst : (slot c.cpu (tableSlot i)).Disjoint (slot c.cpu (tableSlot 1)) :=
    sibling_disjoint (slot_separated c (by change 1 + 1 < i.val + 1; omega))
  have ready : SlotOperation c prepared (tableSlot i) (tableSlot previousSlot) (tableSlot 1) :=
    ⟨prepWork, args.output.trans dst, args.first.trans fst, args.second.trans snd,
      reduced, apartPrev, apartFirst⟩
  have preparedPC : prepared.pc = base + BitVec.ofNat 64 MulSite.precompute.offset := by
    rw [args.pc, pc]
    change base + 116#64 + 12#64 = base + 128#64
    bv_omega
  exact ⟨preparedPC, livePrepared, ready⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table_latch_paired {base : Word} {s t : State} {i : Nat}
    (pcS : s.pc = base + 132#64) (pcT : t.pc = base + 132#64)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (liveS : (runDecoded tableUpdate s).status = .Running) (liveT : (runDecoded tableUpdate t).status = .Running)
    (sp : s.sp = t.sp) (posS : TablePosition s i) (posT : TablePosition t i) :
    ∃ events, events.length = 4 ∧ LinkedExecution (imageAt base) s events (runDecoded tableUpdate s) ∧
      LinkedExecution (imageAt base) t events (runDecoded tableUpdate t) := by
  have bytes : Checked 132 tableUpdate := by decide +kernel
  obtain ⟨_, replayS, pathS⟩ := wrapper_fragment bytes pcS codeS liveS
  obtain ⟨_, replayT, pathT⟩ := wrapper_fragment bytes pcT codeT liveT
  have known : PublicRegisters [22#5, 23#5] s t := by
    refine ⟨pcS.trans pcT.symm, sp, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact posS.index.trans posT.index.symm
    · exact posS.cursor.trans ((congrArg (fun stack => tableAt stack i) sp).trans posT.cursor.symm)
  have trace := (replay_public replayS replayT known (by intro h; contradiction) (by decide +kernel)).1
  exact ⟨_, replayS.event_count, pathS, trace.symm ▸ pathT⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem table_step_paired {base : Word} {c d : Invocation base} {s t : State} {a b : Fp} (i : Fin 16) (starts : 2 ≤ i.val)
    (left : TableAt c s a i.val) (right : TableAt d t b i.val)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (mulS : (imageAt base .product).CodeLoaded s.mem) (mulT : (imageAt base .product).CodeLoaded t.mem)
    (stack : c.cpu.sp = d.cpu.sp) :
    ∃ events, events.length = 464 ∧
      LinkedExecution (imageAt base) s events (runDecoded tableUpdate (tableProductResult s)) ∧
      LinkedExecution (imageAt base) t events (runDecoded tableUpdate (tableProductResult t)) := by
  have pcS : s.pc = base + 116#64 := by simpa only [if_pos i.isLt] using left.pc
  have pcT : t.pc = base + 116#64 := by simpa only [if_pos i.isLt] using right.pc
  have first : (1 : Fin 16).val < i.val := by change 1 < i.val; omega
  obtain ⟨callS, readyS, argsS⟩ := table_inputs c i starts left.work left.live pcS left.index.cursor a (left.entries 1 first)
  obtain ⟨callT, readyT, argsT⟩ := table_inputs d i starts right.work right.live pcT right.index.cursor b (right.entries 1 first)
  have fetched : Checked 116 tableArguments := square_argument_sites.2.2.2.2.1
  obtain ⟨early, prepS, headS⟩ := wrapper_fragment fetched pcS codeS readyS
  obtain ⟨earlyT, prepT, headT⟩ := wrapper_fragment fetched pcT codeT readyT
  have sameStack : s.sp = t.sp := left.work.stack.trans ((congrArg (· - 912#64) stack).trans right.work.stack.symm)
  have sameCursor : s.readReg64 .x23 = t.readReg64 .x23 :=
    left.index.cursor.trans ((congrArg (fun sp => tableAt sp i.val) sameStack).trans right.index.cursor.symm)
  have known : PublicRegisters [23#5] s t := by
    refine ⟨pcS.trans pcT.symm, sameStack, ?_⟩
    intro r member
    simp only [List.mem_singleton] at member
    subst r
    exact sameCursor
  have firstTrace := (replay_public prepS prepT known (by intro h; contradiction) (by decide +kernel)).1
  obtain ⟨middle, middleCount, midS, midT⟩ := MulSite.precompute.paired argsS argsT callS callT
    (headS.keeps_code codeS) (headT.keeps_code codeT) (headS.keeps_code mulS) (headT.keeps_code mulT)
    readyS readyT (ProductPublic.for_slots argsS argsT stack)
  let prev : Fin 16 := ⟨i.val - 1, by have := i.isLt; omega⟩
  have earlier : prev.val < i.val := by change i.val - 1 < i.val; omega
  obtain ⟨_, _, _, _, retS, spS, activeS, _, _, _, _, _, _, r22s, r23s⟩ :=
    table_product_exact c i starts left.work left.live pcS left.index.cursor codeS mulS a (left.entries prev earlier) (left.entries 1 first)
  obtain ⟨_, _, _, _, retT, spT, activeT, _, _, _, _, _, _, r22t, r23t⟩ :=
    table_product_exact d i starts right.work right.live pcT right.index.cursor codeT mulT b (right.entries prev earlier) (right.entries 1 first)
  have midPCs : (tableProductResult s).pc = base + 132#64 := by rw [retS, pcS]; bv_omega
  have midPCt : (tableProductResult t).pc = base + 132#64 := by rw [retT, pcT]; bv_omega
  have posS : TablePosition (tableProductResult s) i.val := ⟨r22s.trans left.index.index, by rw [spS]; exact r23s.trans left.index.cursor⟩
  have posT : TablePosition (tableProductResult t) i.val := ⟨r22t.trans right.index.index, by rw [spT]; exact r23t.trans right.index.cursor⟩
  have endS := (move_table (tableProductResult s) i posS).status.trans activeS
  have endT := (move_table (tableProductResult t) i posT).status.trans activeT
  have bytes : Checked 132 tableUpdate := by decide +kernel
  have frontS : LinkedExecution (imageAt base) s (early ++ middle) (tableProductResult s) := headS.append midS
  have frontT : LinkedExecution (imageAt base) t (early ++ middle) (tableProductResult t) := firstTrace.symm ▸ headT.append midT
  obtain ⟨late, lateCount, tailS, tailT⟩ := table_latch_paired midPCs midPCt
    (frontS.keeps_code codeS) (frontT.keeps_code codeT) endS endT (spS.trans (sameStack.trans spT.symm)) posS posT
  refine ⟨(early ++ middle) ++ late, ?_, frontS.append tailS, frontT.append tailT⟩
  rw [List.length_append, List.length_append, prepS.event_count, middleCount, lateCount]
  rfl

set_option maxRecDepth 20000 in
theorem table_loop_paired {base : Word} {c d : Invocation base} {s t : State} {a b : Fp} (left : Nat) (fits : left ≤ 14)
    (first : TableAt c s a (16 - left)) (second : TableAt d t b (16 - left))
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (mulS : (imageAt base .product).CodeLoaded s.mem) (mulT : (imageAt base .product).CodeLoaded t.mem)
    (stack : c.cpu.sp = d.cpu.sp) :
    ∃ outS outT events, events.length = 464 * left ∧
      LinkedExecution (imageAt base) s events outS ∧ LinkedExecution (imageAt base) t events outT ∧
      TableAt c outS a 16 ∧ TableAt d outT b 16 := by
  induction left generalizing s t with
  | zero => exact ⟨s, t, [], by decide, .nil _ first.live, .nil _ second.live, first, second⟩
  | succ left ih =>
    let i : Fin 16 := ⟨16 - (left + 1), by omega⟩
    have starts : 2 ≤ i.val := by change 2 ≤ 16 - (left + 1); omega
    obtain ⟨early, count, one, two⟩ := table_step_paired i starts first second codeS codeT mulS mulT stack
    obtain ⟨_, _, nextS⟩ := table_step_exact c a i starts first codeS mulS
    obtain ⟨_, _, nextT⟩ := table_step_exact d b i starts second codeT mulT
    have number : i.val + 1 = 16 - left := by change 16 - (left + 1) + 1 = _; omega
    rw [number] at nextS nextT
    obtain ⟨outS, outT, late, lateCount, three, four, finalS, finalT⟩ := ih (by omega) nextS nextT
      (one.keeps_code codeS) (two.keeps_code codeT) (one.keeps_code mulS) (two.keeps_code mulT)
    refine ⟨outS, outT, early ++ late, ?_, one.append three, two.append four, finalS, finalT⟩
    rw [List.length_append, count, lateCount]
    omega

end Crypto.BlsFpPow.ARM64.Standard
