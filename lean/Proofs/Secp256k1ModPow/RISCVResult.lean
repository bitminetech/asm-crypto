import Proofs.Secp256k1ModPow.RISCVSeed
import EthLib.Base.Proofs.ByteOrder

namespace Crypto.Secp256k1.ModPow.RISCV64

open Crypto.RISCV64 (CPU Addr BorrowAgreement)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.HMACSHA256.RISCV64 (enteredFrame enteredFrame_sp restoredFrame restoredFrame_memory
  epilogue_restores frameSlot)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModPow (referenceBytes)
open Crypto.P256.ModMul (NumberBytes)
open EthLib.Base.ByteOrder (ofLE_toLE toLE)

def outputMemory (s : CPU) : Arm64.Memory :=
  writeWords s.mem (s.reg 9) (fun i => s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (32 + 8 * i))) 4

private theorem restored_from_copy (initial copied out : CPU)
    (returns : out = restoredFrame .hkdfExpand copied)
    (stack : copied.reg 2 = (enteredFrame .hkdfExpand initial).reg 2)
    (aligned : (initial.reg 1).toNat % 2 = 0)
    (cells : ∀ i : Fin 104, let p := copied.reg 2 + BitVec.ofNat 64 (96 + i.val)
      copied.mem.cells p = (enteredFrame .hkdfExpand initial).mem.cells p) :
    out.reg 2 = initial.reg 2 ∧ out.pc = initial.reg 1 ∧
      ∀ i : Fin 13, out.reg (frameSlot i.val).register = initial.reg (frameSlot i.val).register := by
  rw [returns]
  exact epilogue_restores .hkdfExpand initial copied stack aligned cells

namespace Invocation
variable {base : Addr} (c : Invocation base)

attribute [local irreducible] opened loopStart loopEnd

theorem loop_stack : c.loopEnd.reg 2 = c.cpu.reg 2 - 208#64 :=
  c.loop_completed.pointers.stack.trans (c.ready_pointers.stack.trans c.opened_state.stack)

theorem loop_dest : c.loopEnd.reg 9 = (destination c.cpu).base :=
  c.loop_completed.pointers.destination.trans (c.ready_pointers.destination.trans c.opened_state.result)

theorem loop_pc : c.loopEnd.pc = base + 156#64 := by
  rw [c.loop_completed.pc, if_pos (by decide : 0 < 256), c.loop_begin, BitVec.add_assoc]
  rfl

theorem loop_result_region : resultSlot c.loopEnd = resultSlot (opened c.cpu) :=
  c.loop_completed.pointers.result_slot.trans c.ready_pointers.result_slot

theorem loop_result_inside (p : Addr) (h : (resultSlot c.loopEnd).Contains p) : (stack c.cpu).Contains p :=
  c.result_inside p (c.loop_result_region ▸ h)

theorem output_separation : ∀ i < 4, ∀ j : Fin 8, 32 ≤
    ((c.loopEnd.reg 2 + BitVec.ofNat 64 (32 + 8 * i) + BitVec.ofNat 64 j.val) - c.loopEnd.reg 9).toNat := by
  intro i fits j
  let p := c.loopEnd.reg 2 + BitVec.ofNat 64 (32 + 8 * i) + BitVec.ofNat 64 j.val
  have here : p = (resultSlot c.loopEnd).base + BitVec.ofNat 64 (8 * i + j.val) := by
    simp only [p, result_slot_base, BitVec.ofNat_add, BitVec.add_assoc]
  have inside : (resultSlot c.loopEnd).Contains p := by
    rw [here]
    exact caller_region_contains_offset _ c.loop_completed.ready.geometry.result_valid _ (by
      change 8 * i + j.val < 32
      have := j.isLt
      omega)
  have away : ¬(destination c.cpu).Contains p := fun h => c.stackTarget p ⟨c.loop_result_inside p inside, h⟩
  rw [c.loop_dest]
  exact caller_outside_delta _ c.target.extent p away

def copiedOut : CPU := run copyOut c.loopEnd

theorem copied_frame :
    c.copiedOut.mem = outputMemory c.loopEnd ∧ c.copiedOut.pc = c.loopEnd.pc + 24#64 ∧
      (∀ r, r ≠ 5#5 → c.copiedOut.reg r = c.loopEnd.reg r) :=
  output_copy c.loopEnd c.output_separation

attribute [local irreducible] copiedOut

theorem loop_cell (p : Addr) (away : ¬(stack c.cpu).Contains p) : c.loopEnd.mem.cells p = c.cpu.mem.cells p := by
  refine (c.loop_completed.frame p ?_ ?_ ?_).trans (c.ready_cell p away)
  · intro h
    have inside := regionSlice_inside (workArea c.loopStart) 0 32 c.ready_round.geometry.stack
      (by change 32 ≤ 128; decide) p h
    exact away (c.area_inside p (c.ready_pointers.work_area ▸ inside))
  · exact fun h => away (c.result_inside p (c.ready_pointers.result_slot ▸ h))

  · exact fun h => away (c.area_inside p (c.ready_pointers.work_area ▸ regionSlice_inside _ 96 32
      c.ready_round.geometry.stack (by change 128 ≤ 128; decide) p h))

theorem output_cell (p : Addr) (away : ¬(destination c.cpu).Contains p) :
    c.copiedOut.mem.cells p = c.loopEnd.mem.cells p := by
  rw [c.copied_frame.1, outputMemory, c.loop_dest]
  exact word_writes_frame _ (destination c.cpu) c.target.extent (by decide : 32 ≤ 32) _ p away

theorem saved_cell (p : Addr) (within : (spillRegion c.cpu).Contains p) :
    c.copiedOut.mem.cells p = (enteredFrame .hkdfExpand c.cpu).mem.cells p := by
  let s := opened c.cpu
  have apart := regionSlices_disjoint (stack c.cpu) 0 128 128 104 c.stack_valid (by decide)
    (by change 232 ≤ 240; decide)
  have away : ¬(workArea s).Contains p := by
    change ¬(workArea (opened c.cpu)).Contains p
    rw [c.opened_area]
    exact fun h => apart p ⟨h, within⟩
  have current : ¬(workArea c.loopStart).Contains p := fun h => away (c.ready_pointers.work_area ▸ h)
  have source : ¬(inputSlot s).Contains p :=
    fun h => away (regionSlice_inside _ 32 32 c.opened_layout.stack (by change 64 ≤ 128; decide) p h)
  have acc : ¬(resultSlot s).Contains p :=
    fun h => away (regionSlice_inside _ 64 32 c.opened_layout.stack (by change 96 ≤ 128; decide) p h)
  have loop := c.loop_completed.frame p
    (fun h => current (regionSlice_inside _ 0 32 c.ready_round.geometry.stack (by change 32 ≤ 128; decide) p h))
    (fun h => acc (c.ready_pointers.result_slot ▸ h))
    (fun h => current (regionSlice_inside _ 96 32 c.ready_round.geometry.stack (by change 128 ≤ 128; decide) p h))
  have out := c.output_cell p (fun h => c.stackTarget p ⟨c.saved_inside p within, h⟩)
  exact out.trans (loop.trans ((c.initialized_cell p source acc).trans
    (congrArg (fun m : Arm64.Memory => m.cells p) c.opened_state.memory)))

theorem copied_stack : c.copiedOut.reg 2 = c.cpu.reg 2 - 208#64 :=
  (c.copied_frame.2.2 2 (by decide)).trans c.loop_stack

def returned : CPU := run leave c.loopEnd

def clearStatus := Crypto.X25519.Invert.RISCV64.scalar (.addi 10 0 0) 2

def cleared : CPU := clearStatus.step c.copiedOut

theorem clear_effect (s : CPU) :
    (clearStatus.step s).reg 2 = s.reg 2 ∧ (clearStatus.step s).reg 10 = 0 ∧ (clearStatus.step s).mem = s.mem := by
  simp (config := {decide := true}) [clearStatus, Crypto.X25519.Invert.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step]
  exact Crypto.RISCV64.reg_zero s

theorem exact_return : c.returned = restoredFrame .hkdfExpand c.cleared := by
  have done (s : CPU) : run leave s = restoredFrame .hkdfExpand (clearStatus.step (run copyOut s)) := by
    have append (a b : List Crypto.X25519.Invert.RISCV64.Op) : run (a ++ b) s = run b (run a s) := List.foldl_append
    rw [exit_split, append, append, unspill_effect]
    rfl
  unfold returned cleared copiedOut
  exact done c.loopEnd

theorem cleared_stack : c.cleared.reg 2 = c.cpu.reg 2 - 208#64 := (clear_effect c.copiedOut).1.trans c.copied_stack

attribute [local irreducible] returned

private theorem saved_slot_cell (i : Fin 104) :
    let p := c.cleared.reg 2 + BitVec.ofNat 64 (96 + i.val)
    c.cleared.mem.cells p = (enteredFrame .hkdfExpand c.cpu).mem.cells p := by
  dsimp only
  rw [show c.cleared.mem = c.copiedOut.mem from (clear_effect c.copiedOut).2.2]
  apply c.saved_cell
  rw [c.cleared_stack, BitVec.ofNat_add, ← BitVec.add_assoc, ← c.saved_base]
  exact caller_region_contains_offset _ c.saved_valid i.val i.isLt

theorem restored : c.returned.reg 2 = c.cpu.reg 2 ∧ c.returned.pc = c.cpu.reg 1 ∧
    ∀ i : Fin 13, c.returned.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register :=
  restored_from_copy c.cpu c.cleared c.returned c.exact_return
    (c.cleared_stack.trans (enteredFrame_sp .hkdfExpand c.cpu).symm) c.returnAligned c.saved_slot_cell

theorem returned_memory : c.returned.mem = c.copiedOut.mem :=
  (congrArg CPU.mem c.exact_return).trans ((restoredFrame_memory .hkdfExpand c.cleared).trans (clear_effect c.copiedOut).2.2)

theorem returned_status : c.returned.reg 10 = 0 := by
  rw [c.exact_return, Crypto.HMACSHA256.RISCV64.returned_other_register _ _ _ (by decide) (by decide +kernel)]
  exact (clear_effect c.copiedOut).2.1

theorem final_cell (p : Addr) (stack : ¬(stack c.cpu).Contains p) (dest : ¬(destination c.cpu).Contains p) :
    c.returned.mem.cells p = c.cpu.mem.cells p := by
  rw [c.returned_memory]
  exact (c.output_cell p dest).trans (c.loop_cell p stack)

theorem result_words : readLimbs c.returned.mem (destination c.cpu).base = readLimbs c.loopEnd.mem (resultSlot c.loopEnd).base := by
  rw [c.returned_memory, c.copied_frame.1, outputMemory, c.loop_dest, result_slot_base]
  rw [show (fun i => c.loopEnd.mem.read64 (c.loopEnd.reg 2 + BitVec.ofNat 64 (32 + 8 * i))) =
      (fun i => c.loopEnd.mem.read64 (c.loopEnd.reg 2 + 32#64 + BitVec.ofNat 64 (8 * i))) from
    funext fun i => congrArg c.loopEnd.mem.read64 (by rw [BitVec.ofNat_add, BitVec.add_assoc])]
  exact memory_copy_words _ _ _ _

def expected : NumberBytes :=
  referenceBytes (toLE 32 (initialModulus c.cpu)) (toLE 32 (initialBase c.cpu)) (toLE 32 (initialExponent c.cpu))

theorem result_bytes {out : CPU} (agrees : BorrowAgreement (scopeAt base c.cpu).protected c.returned out) :
    toLE 32 (readLimbs out.mem (destination c.cpu).base).value = c.expected := by
  rw [read_limbs_of_agreement c.returned.mem out.mem _ c.target.extent (by decide : 32 ≤ 32)
      (fun p hit => (agrees.memory p (.inr (.inr hit))).symm), c.result_words]
  change toLE 32 (accumulator c.loopEnd) = c.expected
  have m : initialModulus c.cpu < 256 ^ 32 := (readLimbs c.cpu.mem (configuration c.cpu).base).value_lt
  have a : initialBase c.cpu < 256 ^ 32 := (readLimbs c.cpu.mem (input c.cpu).base).value_lt
  have e : initialExponent c.cpu < 256 ^ 32 := (readLimbs c.cpu.mem (exponentInput c.cpu).base).value_lt
  rw [c.loop_completed.value, c.ready_modulus, c.ready_base, c.ready_exponent,
    expected, referenceBytes, ofLE_toLE, ofLE_toLE, ofLE_toLE, Nat.mod_eq_of_lt m, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt e]

end Invocation

end Crypto.Secp256k1.ModPow.RISCV64
