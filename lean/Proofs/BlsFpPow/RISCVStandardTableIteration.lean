import Proofs.BlsFpPow.RISCVStandardTableState
import Proofs.BlsFpPow.RISCVStandardTableLatch
import Proofs.BlsFpPow.RISCVStandardProductStage

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute copyLoop runCopy Copied)

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpMul (referenceValue)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography.Bls (Fp)

private theorem slot_for_table {base : Addr} (c : Invocation base) {s : CPU}
    (frame : CallerFrame c s) (j : Fin 16) : (slot c.cpu (digitSlot j)).base = tableAddress s j.val := by
  rw [slot_address, tableAddress, frame.work.stack]
  rfl

private theorem table_previous {s : CPU} (j : Fin 16) (positive : 0 < j.val) :
    tableAddress s j.val - 48#64 = tableAddress s (j.val - 1) := by
  unfold tableAddress
  rw [Nat.sub_add_cancel positive, Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]
  change s.reg 2#5 + BitVec.ofNat 64 (48 * j.val) + 48#64 - 48#64 = _
  exact BitVec.add_sub_cancel _ _

private theorem table_next_value {base : Addr} (c : Invocation base) (n : Nat) :
    referenceValue (tableValue c n) (tableValue c 1) = tableValue c (n + 1) := by
  unfold tableValue
  rw [fp_power_one]
  exact table_next (inputFp c) n

private theorem cursor_next (s : CPU) (n : Nat) : tableAddress s n + 48#64 = tableAddress s (n + 1) := by
  unfold tableAddress
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
  congr 2

def tableStep (base : Addr) (s : CPU) : CPU :=
  execute tableLatch (childOutput base 0 (execute tableArgs s))

def tableStepEvents (base : Addr) (s : CPU) : List (List Access) :=
  observations tableArgs s ++ (productEvents base 0 (execute tableArgs s) ++
    observations tableLatch (childOutput base 0 (execute tableArgs s)))

theorem table_step_count (base : Addr) (s : CPU) :
    (tableStepEvents base s).length = Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.length + 8 := by
  simp only [tableStepEvents, List.length_append, product_count]
  have a : (observations tableArgs s).length = 3 := rfl
  have b : (observations tableLatch (childOutput base 0 (execute tableArgs s))).length = 4 := rfl
  rw [a, b]
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
theorem table_iteration_exact {base : Addr} (c : Invocation base) {s : CPU} (j : Fin 16) (minimum : 2 ≤ j.val)
    (current : TableAt c s j.val) (images : Images base s) :
    Native base s (tableStepEvents base s) (tableStep base s) ∧ TableAt c (tableStep base s) (j.val + 1) ∧
      ProductOperands c 0 (execute tableArgs s) (digitSlot j) (digitSlot ⟨j.val - 1, by have := j.isLt; omega⟩) (digitSlot 1) ∧
      (execute tableArgs s).pc = callAddress base 0 ∧ (childOutput base 0 (execute tableArgs s)).pc = base + BitVec.ofNat 64 140 := by
  let old : Fin 16 := ⟨j.val - 1, by have := j.isLt; omega⟩
  let prepped := execute tableArgs s
  let returned := childOutput base 0 prepped
  let out := execute tableLatch returned
  have pc : s.pc = base + BitVec.ofNat 64 128 := by simpa only [if_pos j.isLt] using current.pc
  have prepareRun := table_args_path c pc images.wrapper images.wrapPlacement
  have setup := table_args_effect s
  have staged := current.frame.pure setup.stack setup.output setup.exponent setup.memory
  have pcCall : prepped.pc = callAddress base 0 := by rw [setup.pc, pc, BitVec.add_assoc]; rfl
  have dest : prepped.reg 12#5 = (slot c.cpu (digitSlot j)).base :=
    setup.dest.trans (current.cursor.trans (slot_for_table c current.frame j).symm)
  have lhs : prepped.reg 10#5 = (slot c.cpu (digitSlot old)).base := by
    rw [setup.left, current.cursor, table_previous j (by omega), slot_for_table c current.frame old]
  have rhs : prepped.reg 11#5 = (slot c.cpu (digitSlot 1)).base := by
    rw [setup.right, current.frame.work.stack, slot_address]
    rfl
  have args : ProductOperands c 0 prepped (digitSlot j) (digitSlot old) (digitSlot 1) :=
    ⟨staged.work, dest, lhs, rhs, by intro h; have e := congrArg Fin.val h; simp [digitSlot, old] at e; omega, by intro h; have e := congrArg Fin.val h; simp [digitSlot] at e; omega⟩
  have oldInput (k : Fin 16) (earlier : k.val < j.val) :
      (slotWords c.cpu prepped (digitSlot k)).value = tableValue c k.val := by
    unfold slotWords
    rw [setup.memory]
    exact current.entry k earlier
  have canonical : @RightCanonical base c prepped (digitSlot 1) := by
    change (slotWords c.cpu prepped (digitSlot 1)).value < Crypto.BlsFpNeg.modulus
    rw [oldInput 1 (by change 1 < j.val; omega)]
    exact (Fp.powNat (inputFp c) (1 : Fin 16).val).lt
  obtain ⟨answer, product, after, done⟩ := product_stage_exact c 0 args canonical staged pcCall (images.wrapper_run prepareRun)
  have lanes := product_keeps_lanes c 0 args done
  have atLatch : returned.pc = base + BitVec.ofNat 64 140 := by
    rw [product_return_pc c 0 done, returnAddress, callAddress, BitVec.add_assoc]
    rfl
  have keptIndex : returned.reg 19#5 = BitVec.ofNat 64 j.val := lanes.2.2.2.1.trans (setup.counter.trans current.index)
  have effect := table_latch_effect returned j keptIndex
  have code := product.keep_images (images.wrapper_run prepareRun)
  have latch := table_latch_path c atLatch code.wrapper code.wrapPlacement
  have path := (Native.ofWrapper prepareRun).append (product.append (Native.ofWrapper latch))
  have ⟨choosePC, chooseIndex, chooseCursor, mem, sp, destReg, expReg⟩ := effect
  refine ⟨path, ⟨after.pure sp destReg expReg mem, ?_, ?_, ?_, ?_⟩, args, pcCall, atLatch⟩
  · change out.pc = _
    rw [choosePC, atLatch]
    by_cases more : j.val + 1 < 16 <;> simp only [more, if_true, if_false] <;> bv_omega
  · change out.reg 19#5 = _
    rw [chooseIndex, keptIndex, BitVec.ofNat_add]
  · change out.reg 20#5 = _
    have stack : (tableStep base s).reg 2#5 = s.reg 2#5 := sp.trans (lanes.1.trans setup.stack)
    rw [chooseCursor, lanes.2.2.2.2, setup.cursor, current.cursor, cursor_next]
    unfold tableAddress
    rw [stack]
  · intro k next
    change (readLimbs out.mem (slot c.cpu (digitSlot k)).base).value = _
    rw [mem]
    by_cases same : k = j
    · subst k
      change (slotWords c.cpu returned (digitSlot j)).value = _
      obtain ⟨written, value⟩ := product_word c 0 args done
      rw [written, value, oldInput old (by change j.val - 1 < j.val; omega),
        oldInput 1 (by change 1 < j.val; omega)]
      change referenceValue (tableValue c old.val) (tableValue c 1) = tableValue c j.val
      rw [table_next_value]
      have index : old.val + 1 = j.val := by
        change j.val - 1 + 1 = j.val
        omega
      exact congrArg (tableValue c) index
    · have earlier : k.val < j.val := by
        have unequal : k.val ≠ j.val := fun h => same (Fin.ext h)
        omega
      have apart : (slot c.cpu (digitSlot j)).Disjoint (slot c.cpu (digitSlot k)) :=
        fun p h => slot_separate c (digitSlot k) (digitSlot j) (by change k.val + 1 < j.val + 1; omega) p ⟨h.2, h.1⟩
      change (slotWords c.cpu returned (digitSlot k)).value = _
      rw [product_other_slot c 0 args done apart]
      exact oldInput k earlier

theorem table_iteration {base : Addr} (c : Invocation base) {s : CPU} (j : Fin 16) (minimum : 2 ≤ j.val)
    (current : TableAt c s j.val) (images : Images base s) :
    ∃ out events, events.length = Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.length + 8 ∧
      Native base s events out ∧ TableAt c out (j.val + 1) := by
  obtain ⟨run, ready, _⟩ := table_iteration_exact c j minimum current images
  exact ⟨_, _, table_step_count base s, run, ready⟩

end Crypto.BlsFpPow.RISCV64.Standard
