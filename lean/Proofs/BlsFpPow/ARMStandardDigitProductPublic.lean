import Proofs.BlsFpPow.ARMStandardDigitProduct
import Proofs.BlsFpPow.ARMStandardProductPublic
import Proofs.BlsFpPow.ARMDigitProductPublic

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.ARM64 (tableInput stagedCode)
open Crypto.BlsFpPow.ARM64 (selectIndex select_index tableOffset)
open Crypto.Kzg.FrInverse.ARM64 (sibling_disjoint)
open EthLib.Cryptography.Bls (Fp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem digit_inputs {base : Word} (c : Invocation base) {s : State} (digit : Fin 16)
    (nonzero : 0 < digit.val) (work : WorkingMemory c s) (live : s.status = .Running)
    (pc : s.pc = base + 368#64) (index : s.readReg64 .x22 = BitVec.ofNat 64 digit.val)
    (a : Fp) (selected : (readWords s.mem (slot c.cpu (tableSlot digit)).base).value = powerValue a digit.val) :
    let prepared := runDecoded digitSetup s
    prepared.pc = base + BitVec.ofNat 64 MulSite.product.offset ∧ prepared.status = .Running ∧
      SlotOperation c prepared 1 0 (tableSlot digit) := by
  let indexed := runDecoded selectIndex s
  let prepared := runDecoded digitSetup s
  have indexedFacts := select_index s digit.val index
  have args := prepare_digit indexed (tableOffset digit.val) indexedFacts.offset
  have preparedEq : prepared = runDecoded digitArguments indexed := by simp only [prepared, digitSetup, run_append, indexed]
  have memory : prepared.mem = s.mem := by rw [preparedEq, args.memory, indexedFacts.memory]
  have stack : prepared.sp = s.sp := by rw [preparedEq, args.stack, indexedFacts.stack]
  have active : prepared.status = .Running := by rw [preparedEq, args.live, indexedFacts.status]; exact live
  have preparedPC : prepared.pc = base + BitVec.ofNat 64 MulSite.product.offset := by
    rw [preparedEq, args.pc, indexedFacts.pc, pc]
    change base + 368#64 + 12#64 + 12#64 = base + 392#64
    bv_omega
  have prepWork := work.move memory stack
  have src : indexed.sp = (slot c.cpu 0).base := by
    rw [slot_base, indexedFacts.stack, work.stack]
    simp
  have dst : indexed.sp + 48#64 = (slot c.cpu 1).base := by
    rw [slot_base, indexedFacts.stack, work.stack]
    rfl
  have sel : indexed.sp + tableOffset digit.val = (slot c.cpu (tableSlot digit)).base := by
    rw [slot_table, indexedFacts.stack, work.stack]
    rfl
  have output : prepared.readReg64 .x2 = (slot c.cpu 1).base := by rw [preparedEq]; exact args.output.trans dst
  have left : prepared.readReg64 .x0 = (slot c.cpu 0).base := by rw [preparedEq]; exact args.first.trans src
  have right : prepared.readReg64 .x1 = (slot c.cpu (tableSlot digit)).base := by rw [preparedEq]; exact args.second.trans sel
  have reduced : (tableInput prepared.mem (slot c.cpu (tableSlot digit)).base).value < Crypto.BlsFpNeg.modulus := by
    rw [memory]
    change (readWords s.mem (slot c.cpu (tableSlot digit)).base).value < _
    rw [selected]
    exact (Fp.powNat a digit.val).lt
  have apartAcc : (slot c.cpu 1).Disjoint (slot c.cpu 0) :=
    sibling_disjoint (slot_separated c (by decide : (0 : Slot).val < (1 : Slot).val))
  have apartTable : (slot c.cpu 1).Disjoint (slot c.cpu (tableSlot digit)) :=
    slot_separated c (by change 1 < digit.val + 1; omega)
  have ready : SlotOperation c prepared 1 0 (tableSlot digit) :=
    ⟨prepWork, output, left, right, reduced, apartAcc, apartTable⟩
  exact ⟨preparedPC, active, ready⟩

def digitResult (s : State) : State :=
  runDecoded stagedCode (Crypto.ChaCha20.ARM64.execute MulSite.product.instruction (runDecoded digitSetup s))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem digit_product_paired {base : Word} {c d : Invocation base} {s t : State} (digit : Fin 16)
    (nonzero : 0 < digit.val) (workS : WorkingMemory c s) (workT : WorkingMemory d t)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (pcS : s.pc = base + 368#64) (pcT : t.pc = base + 368#64)
    (indexS : s.readReg64 .x22 = BitVec.ofNat 64 digit.val) (indexT : t.readReg64 .x22 = BitVec.ofNat 64 digit.val)
    (a b : Fp)
    (selectedS : (readWords s.mem (slot c.cpu (tableSlot digit)).base).value = powerValue a digit.val)
    (selectedT : (readWords t.mem (slot d.cpu (tableSlot digit)).base).value = powerValue b digit.val)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (mulS : (imageAt base .product).CodeLoaded s.mem) (mulT : (imageAt base .product).CodeLoaded t.mem)
    (stack : c.cpu.sp = d.cpu.sp) :
    ∃ events, events.length = 463 ∧ LinkedExecution (imageAt base) s events (digitResult s) ∧
      LinkedExecution (imageAt base) t events (digitResult t) := by
  obtain ⟨inputPCs, readyS, operandsS⟩ := digit_inputs c digit nonzero workS liveS pcS indexS a selectedS
  obtain ⟨inputPCt, readyT, operandsT⟩ := digit_inputs d digit nonzero workT liveT pcT indexT b selectedT
  let midS := runDecoded selectIndex s
  let midT := runDecoded selectIndex t
  have effectS := select_index s digit.val indexS
  have effectT := select_index t digit.val indexT
  have firstBytes : Checked 368 selectIndex := by decide +kernel
  obtain ⟨head, firstPrepS, startS⟩ := wrapper_fragment firstBytes pcS codeS (effectS.status.trans liveS)
  obtain ⟨headT, firstPrepT, startT⟩ := wrapper_fragment firstBytes pcT codeT (effectT.status.trans liveT)
  have sameStack : s.sp = t.sp := workS.stack.trans ((congrArg (· - 912#64) stack).trans workT.stack.symm)
  have firstTrace : head = headT := firstPrepS.decoded_events.trans
    ((Crypto.BlsFpPow.ARM64.select_index_trace (pcS.trans pcT.symm) sameStack).trans firstPrepT.decoded_events.symm)
  have midPCs : midS.pc = base + 380#64 := by rw [effectS.pc, pcS, BitVec.add_assoc]; rfl
  have midPCt : midT.pc = base + 380#64 := by rw [effectT.pc, pcT, BitVec.add_assoc]; rfl
  have readyEqS : runDecoded digitSetup s = runDecoded digitArguments midS := by simp only [digitSetup, run_append, midS]
  have readyEqT : runDecoded digitSetup t = runDecoded digitArguments midT := by simp only [digitSetup, run_append, midT]
  have restBytes : Checked 380 digitArguments := by decide +kernel
  obtain ⟨tail, prepS, restS⟩ := wrapper_fragment restBytes midPCs (startS.keeps_code codeS) (readyEqS ▸ readyS)
  obtain ⟨tailT, prepT, restT⟩ := wrapper_fragment restBytes midPCt (startT.keeps_code codeT) (readyEqT ▸ readyT)
  have cursors : PublicRegisters [9#5] midS midT := by
    refine ⟨midPCs.trans midPCt.symm, effectS.stack.trans (sameStack.trans effectT.stack.symm), ?_⟩
    intro r member
    simp only [List.mem_singleton] at member
    subst r
    exact effectS.offset.trans effectT.offset.symm
  have restTrace : tail = tailT := (replay_public prepS prepT cursors (by intro h; contradiction) (by decide +kernel)).1
  have firstS : LinkedExecution (imageAt base) s (head ++ tail) (runDecoded digitSetup s) := by
    rw [readyEqS]
    exact startS.append restS
  have firstT : LinkedExecution (imageAt base) t (head ++ tail) (runDecoded digitSetup t) := by
    rw [readyEqT, firstTrace, restTrace]
    exact startT.append restT
  obtain ⟨segment, length, childS, childT⟩ := MulSite.product.paired operandsS operandsT inputPCs inputPCt
    (firstS.keeps_code codeS) (firstT.keeps_code codeT) (firstS.keeps_code mulS) (firstT.keeps_code mulT)
    readyS readyT (ProductPublic.for_slots operandsS operandsT stack)
  refine ⟨(head ++ tail) ++ segment, ?_, firstS.append childS, firstT.append childT⟩
  rw [List.length_append, List.length_append, firstPrepS.event_count, prepS.event_count, length]
  rfl

end Crypto.BlsFpPow.ARM64.Standard
