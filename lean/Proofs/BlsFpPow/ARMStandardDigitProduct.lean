import Proofs.BlsFpPow.ARMStandardTableProduct

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.ARM64 (tableInput)
open Crypto.BlsFpPow.ARM64 (selectIndex select_index tableOffset)
open Crypto.Kzg.FrInverse.ARM64 (sibling_disjoint)
open EthLib.Cryptography.Bls (Fp)

def digitSetup : List Instr := selectIndex ++ digitArguments

theorem digit_setup_bytes : Checked 368 digitSetup := by decide +kernel

theorem digit_setup_frame (s : State) : RegisterFrame keepSquare s (runDecoded digitSetup s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem digit_product {base : Word} (c : Invocation base) {s : State} (digit : Fin 16)
    (nonzero : 0 < digit.val)
    (work : WorkingMemory c s) (live : s.status = .Running) (pc : s.pc = base + 368#64)
    (index : s.readReg64 .x22 = BitVec.ofNat 64 digit.val)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (product : (imageAt base .product).CodeLoaded s.mem)
    (a : Fp) (n : Nat)
    (acc : (readWords s.mem (slot c.cpu 0).base).value = powerValue a n)
    (selected : (readWords s.mem (slot c.cpu (tableSlot digit)).base).value = powerValue a digit.val) :
    ∃ out events,
      LinkedExecution (imageAt base) s events out ∧
      (readWords out.mem (slot c.cpu 1).base).value = powerValue a (n + digit.val) ∧
      (∀ j, (slot c.cpu 1).Disjoint (slot c.cpu j) →
        readWords out.mem (slot c.cpu j).base = readWords s.mem (slot c.cpu j).base) ∧
      out.pc = s.pc + 28#64 ∧ out.sp = s.sp ∧ out.status = .Running ∧ WorkingMemory c out ∧
      (imageAt base .wrapper).CodeLoaded out.mem ∧ (imageAt base .product).CodeLoaded out.mem ∧
      out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.readReg64 .x21 = s.readReg64 .x21 ∧ out.readReg64 .x22 = s.readReg64 .x22 ∧
      out.readReg64 .x23 = s.readReg64 .x23 := by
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
  obtain ⟨_, _, prep⟩ := wrapper_fragment digit_setup_bytes pc wrapper active
  obtain ⟨result, events, facts, walk⟩ :=
    execute_product c .product ready preparedPC (prep.keeps_code wrapper) (prep.keeps_code product) active
  have resultValue := facts.power a n digit.val (by rw [memory]; exact acc) (by rw [memory]; exact selected)
  have whole := prep.append walk
  have saved := digit_setup_frame s
  refine ⟨_, _, whole, resultValue, ?_, ?_, ?_, facts.active, ?_, whole.keeps_code wrapper,
    whole.keeps_code product, ?_, ?_, ?_, ?_, ?_⟩
  · intro j separate
    rw [facts.other j separate, memory]
  · rw [facts.returnPC, preparedEq, args.pc, indexedFacts.pc, BitVec.add_assoc]; bv_omega
  · exact facts.stack.trans stack
  · refine ⟨facts.stack.trans (stack.trans work.stack), facts.held, ?_, ?_, facts.saved⟩
    · intro addr size readable
      exact linked_keeps_read whole addr size (work.readable addr size readable)
    · intro addr size
      exact (linked_keeps_write whole addr size).trans (work.writable addr size)
  · exact facts.destination.trans (saved.regs 19#5 (by decide))
  · exact facts.exponent.trans (saved.regs 20#5 (by decide))
  · exact facts.index.trans (saved.regs 21#5 (by decide))
  · exact facts.digit.trans (saved.regs 22#5 (by decide))
  · exact facts.cursor.trans (saved.regs 23#5 (by decide))

end Crypto.BlsFpPow.ARM64.Standard
