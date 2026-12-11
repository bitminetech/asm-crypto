import Proofs.BlsFpFromBytes64.ARMCallProjection
import Proofs.BlsFpFromBytes64.ARMMulGeometry

namespace Crypto.BlsFpFromBytes64.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (call_state)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)

structure MulEntry (i : MulSite) (base : Word) (initial current entry : State) : Prop where
  pc : entry.pc = mulBase base
  returns : entry.readReg64 .lr = base + BitVec.ofNat 64 (i.stage.callOffset + 4)
  live : entry.status = .Running
  stack : entry.sp = (low initial).base
  result : entry.readReg64 .x2 = (i.target initial).base
  left : entry.readReg64 .x0 = (i.left initial).base
  right : entry.readReg64 .x1 = (tableRegion base i.table).base
  memory : entry.mem = current.mem
  dst : entry.readReg64 .x19 = (output initial).base
  src : entry.readReg64 .x20 = (input initial).base

theorem mul_entry (i : MulSite) {base : Word} {initial current : State} (p : Pointers initial current)
    (pc : current.pc = base + i.stage.offset) (live : current.status = .Running) :
    MulEntry i base initial current (entered i.stage current) := by
  have args := prepare_arguments i.stage base current pc
  have addrs := entered_addresses i.stage pc
  have target : (imageAt base i.stage.callee).base = mulBase base := by cases i <;> rfl
  refine ⟨addrs.1.trans target, addrs.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [entered, Stage.branch, call_state] using args.live.trans live
  · simpa only [entered, Stage.branch, call_state] using args.stack.trans p.localStack
  · change (entered i.stage current).readReg64 (.gpr 2) = _
    rw [entered_keeps_reg i.stage current 2 (by decide), mul_target_address]
    cases i <;> simpa only [stateArgs, MulSite.stage, Stage.values, p.localStack, Bool.false_eq_true, if_false, if_true, BitVec.add_zero] using args.second
  · change (entered i.stage current).readReg64 (.gpr 0) = _
    rw [entered_keeps_reg i.stage current 0 (by decide), mul_left_address]
    cases i <;> simpa only [stateArgs, MulSite.stage, Stage.values, p.localStack, Bool.false_eq_true, if_false, if_true, BitVec.add_zero] using args.output
  · change (entered i.stage current).readReg64 (.gpr 1) = _
    rw [entered_keeps_reg i.stage current 1 (by decide)]
    cases i <;> simpa only [stateArgs, MulSite.stage, Stage.values, MulSite.table] using args.first
  · simpa only [entered, Stage.branch, call_state] using args.mem
  · change (entered i.stage current).readReg64 (.gpr 19) = _
    rw [entered_keeps_reg i.stage current 19 (by decide)]
    exact args.dst.trans p.result
  · change (entered i.stage current).readReg64 (.gpr 20) = _
    rw [entered_keeps_reg i.stage current 20 (by decide)]
    exact args.src.trans p.input

private theorem table_reads (m : Arm64.Memory) (region : Region)
    (grant : ∀ p, region.Contains p → m.canRead p 1 = true) (valid : region.Valid)
    (extent : 48 ≤ region.bytes) : BlsFpMul.ARM64.TableReads m region.base := by
  have atWord (offset : Nat) (fits : offset + 8 ≤ 48) :=
    caller_region_read m region valid grant offset 8 (fits.trans extent)
  refine ⟨?_, atWord 8 (by decide), atWord 16 (by decide), atWord 24 (by decide),
    atWord 32 (by decide), atWord 40 (by decide)⟩
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using atWord 0 (by decide)

theorem mul_operands (i : MulSite) {base : Word} (c : Invocation base) {curr entry : State}
    (facts : MulEntry i base c.cpu curr entry) (ctx : Context c.cpu entry) :
    BlsFpMul.ARM64.StagedOperands entry := by
  have frame : BlsFpMul.ARM64.frameAddress entry = (mulStack c.cpu).base := by
    rw [BlsFpMul.ARM64.frameAddress, facts.stack, low_address, mul_stack_base, BitVec.sub_sub]
    rfl
  have table : BlsFpMul.ARM64.stagedTableAddress entry = (tableRegion base .mulModulus).base := by
    rw [BlsFpMul.ARM64.stagedTableAddress, facts.pc]
    rfl
  have tableSize : (tableRegion base i.table).bytes = 48 := by cases i <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [facts.left]
    exact table_reads _ _ (fun p h => ctx.read (c.stackRead p (mul_left_inside c i p h)))
      (mul_left_valid c i) (by change 48 ≤ 48; decide)
  · intro off member
    rw [facts.right]
    simp only [BlsFpMul.ARM64.offsets, List.mem_cons, List.not_mem_nil, or_false] at member
    have word (n : Nat) (fits : n + 8 ≤ 48) := ctx.read (caller_region_read _ _ (c.tableValid i.table)
      (c.tableRead i.table) n 8 (tableSize.symm ▸ fits))
    obtain rfl | rfl | rfl | rfl | rfl | rfl := member
    · simpa using word 0 (by decide)
    · exact word 8 (by decide)
    · exact word 16 (by decide)
    · exact word 24 (by decide)
    · exact word 32 (by decide)
    · exact word 40 (by decide)
  · rw [facts.right]
    change (readWords entry.mem (tableRegion base i.table).base).value < modulus
    rw [ctx.table_words c i.table (by rw [tableSize])]
    cases i
    · simpa only [MulSite.table, c.squaredValue] using radix_squared_canonical
    · simpa only [MulSite.table, c.cubedValue] using radix_cubed_canonical
  · rw [table]
    exact table_reads _ _ (fun p h => ctx.read (c.tableRead .mulModulus p h))
      (c.tableValid .mulModulus) (by change 48 ≤ 56; decide)
  · rw [table]
    exact ctx.read (caller_region_read _ _ (c.tableValid .mulModulus) (c.tableRead .mulModulus) 48 8 (by change 48 + 8 ≤ 56; decide))
  · rw [table]
    exact ctx.inverse c
  · rw [table]
    change readWords entry.mem (tableRegion base .mulModulus).base = _
    exact (ctx.table_words c .mulModulus (by change 48 ≤ 56; decide)).trans c.mulModulus
  · intro idx
    rw [facts.result]
    exact ctx.write (caller_region_write _ _ (mul_target_valid c i)
      (fun p h => c.stackWrite p (mul_target_inside c i p h)) _ _
      (by have := idx.isLt; change _ ≤ 48; omega))
  · rw [frame, mul_stack_base]
    exact aligned_sub _ _ (beq_iff_eq.mp c.alignedStack) (by decide)
  · intro idx
    rw [frame]
    exact ctx.read (caller_region_read _ _ (mul_stack_valid c)
      (fun p h => c.stackRead p (mul_stack_inside c p h)) _ _
      (by have := idx.isLt; change _ ≤ 32; omega))
  · intro idx
    rw [frame]
    exact ctx.write (caller_region_write _ _ (mul_stack_valid c)
      (fun p h => c.stackWrite p (mul_stack_inside c p h)) _ _
      (by have := idx.isLt; change _ ≤ 32; omega))
  · rw [frame, facts.left]
    exact apart_from_disjoint (mul_stack_valid c) (mul_left_valid c i) (mul_stack_left c i)
  · rw [frame, facts.right, ← tableSize]
    exact apart_from_disjoint (mul_stack_valid c) (c.tableValid i.table) (mul_stack_table c i.table)
  · rw [frame, table]
    exact apart_from_disjoint (mul_stack_valid c) (c.tableValid .mulModulus) (mul_stack_table c .mulModulus)
  · rw [facts.result, frame]
    exact apart_from_disjoint (mul_target_valid c i) (mul_stack_valid c)
      (fun p hit => mul_stack_target c i p hit.symm)

end Crypto.BlsFpFromBytes64.ARM64
