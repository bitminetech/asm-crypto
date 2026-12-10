import Proofs.BlsFpPow.ARMStandardTableProduct

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.ARM64 (tableInput)
open Crypto.BlsFpPow.ARM64 (tableAt)
open Crypto.Kzg.FrInverse.ARM64 (sibling_disjoint)
open EthLib.Cryptography.Bls (Fp)

def tableProductResult (s : State) : State :=
  runDecoded Crypto.BlsFpMul.ARM64.stagedCode (Crypto.ChaCha20.ARM64.execute MulSite.precompute.instruction (runDecoded tableArguments s))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem table_product_exact {base : Word} (c : Invocation base) {s : State} (i : Fin 16) (starts : 2 ≤ i.val)
    (work : WorkingMemory c s) (live : s.status = .Running) (pc : s.pc = base + 116#64)
    (cursor : s.readReg64 .x23 = tableAt s.sp i.val)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (product : (imageAt base .product).CodeLoaded s.mem)
    (a : Fp)
    (previous : (readWords s.mem (slot c.cpu (tableSlot ⟨i.val - 1, by have := i.isLt; omega⟩)).base).value =
      powerValue a (i.val - 1))
    (first : (readWords s.mem (slot c.cpu (tableSlot 1)).base).value = powerValue a 1) :
    ∃ events,
      LinkedExecution (imageAt base) s events (tableProductResult s) ∧
      (readWords (tableProductResult s).mem (slot c.cpu (tableSlot i)).base).value = powerValue a i.val ∧
      (∀ j, (slot c.cpu (tableSlot i)).Disjoint (slot c.cpu j) →
        readWords (tableProductResult s).mem (slot c.cpu j).base = readWords s.mem (slot c.cpu j).base) ∧
      (tableProductResult s).pc = s.pc + 16#64 ∧ (tableProductResult s).sp = s.sp ∧ (tableProductResult s).status = .Running ∧ WorkingMemory c (tableProductResult s) ∧
      (imageAt base .wrapper).CodeLoaded (tableProductResult s).mem ∧ (imageAt base .product).CodeLoaded (tableProductResult s).mem ∧
      (tableProductResult s).readReg64 .x19 = s.readReg64 .x19 ∧ (tableProductResult s).readReg64 .x20 = s.readReg64 .x20 ∧
      (tableProductResult s).readReg64 .x21 = s.readReg64 .x21 ∧ (tableProductResult s).readReg64 .x22 = s.readReg64 .x22 ∧
      (tableProductResult s).readReg64 .x23 = s.readReg64 .x23 := by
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
  have fetched : Checked 116 tableArguments := square_argument_sites.2.2.2.2.1
  obtain ⟨_, _, prep⟩ := wrapper_fragment fetched pc wrapper livePrepared
  obtain ⟨result, events, resultFacts, walk⟩ :=
    execute_product c .precompute ready preparedPC (prep.keeps_code wrapper) (prep.keeps_code product) livePrepared
  have resultValue := resultFacts.power a (i.val - 1) 1 (by rw [memory]; exact previous) (by rw [memory]; exact first)
  have arithmetic : i.val - 1 + 1 = i.val := by omega
  rw [arithmetic] at resultValue
  have whole := prep.append walk
  have saved := table_args_frame s
  unfold tableProductResult
  refine ⟨_, whole, resultValue, ?_, ?_, ?_, resultFacts.active, ?_,
    whole.keeps_code wrapper, whole.keeps_code product, ?_, ?_, ?_, ?_, ?_⟩
  · intro j separate
    rw [resultFacts.other j separate, memory]
  · rw [resultFacts.returnPC, args.pc, BitVec.add_assoc]; rfl
  · exact resultFacts.stack.trans stack
  · refine ⟨resultFacts.stack.trans (stack.trans work.stack), resultFacts.held, ?_, ?_, resultFacts.saved⟩
    · intro addr size readable
      exact linked_keeps_read whole addr size (work.readable addr size readable)
    · intro addr size
      exact (linked_keeps_write whole addr size).trans (work.writable addr size)
  · exact resultFacts.destination.trans (saved.regs 19#5 (by decide))
  · exact resultFacts.exponent.trans (saved.regs 20#5 (by decide))
  · exact resultFacts.index.trans (saved.regs 21#5 (by decide))
  · exact resultFacts.digit.trans (saved.regs 22#5 (by decide))
  · exact resultFacts.cursor.trans (saved.regs 23#5 (by decide))

end Crypto.BlsFpPow.ARM64.Standard
