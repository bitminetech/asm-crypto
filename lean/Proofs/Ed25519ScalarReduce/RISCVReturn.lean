import Proofs.Ed25519ScalarReduce.RISCVFinalRun

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

open Crypto.Baseline
open Crypto.RISCV64 (CPU Reg Addr Instruction)
open Crypto.Poly1305.RISCV64 (Op execute scalar callerLeave callerEnter savedBase savedOffset frameSlotAddress
  caller_enter_saved caller_enter_execution caller_return_slot caller_return_memory caller_return_stack caller_return_pc align_link)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)
open Crypto.P256.ModAdd.RISCV64 (writeLimbs)
open Crypto.P256.ModMul.RISCV64 (saved_words)

def returned (s : CPU) := execute release (afterFinal s)

attribute [local irreducible] afterFinal finalEntry lowerEntry

private theorem Invocation.save_held {base : Addr} (call : Invocation base) (p : Addr)
    (saves : (savedRegion call.cpu).Contains p) :
    (stackRegion call.cpu).Contains p ∧ ¬ (workRegion call.cpu).Contains p := by
  have located : (regionSlice (stackRegion call.cpu) 160 104).Contains p := saved_slice call.cpu ▸ saves
  refine ⟨regionSlice_inside _ 160 104 call.stack.valid (by change 264 ≤ 272; decide) p located, ?_⟩
  exact fun work => regionSlices_disjoint _ 0 160 160 104 call.stack.valid
    (by decide) (by change 264 ≤ 272; decide) p ⟨work, located⟩

private theorem Invocation.final_child_preserves_saves {base : Addr} (call : Invocation base) {answer}
    (body : FinalRun base call.cpu answer) (p : Addr) (hit : (savedRegion call.cpu).Contains p) :
    (afterFinal call.cpu).mem.cells p = (finalEntry call.cpu).mem.cells p := by
  let t := ScalarMul.RISCV64.reordered (finalEntry call.cpu)
  have kept := call.save_held p hit
  have g := call.final_footprint
  have v := call.final_regions
  have safeLocal : ¬ (Crypto.P256.ModMul.RISCV64.stackRegion t).Contains p := by
    rw [g.stack]
    intro stack
    have bound : (workRegion call.cpu).Valid := regionSlice_valid _ 0 160 call.stack.valid (by change 160 ≤ 272; decide)
    have first : regionSlice (workRegion call.cpu) 0 32 = regionSlice (stackRegion call.cpu) 0 32 := by
      simp only [workRegion, regionSlice, BitVec.add_zero]
    rw [← first] at stack
    exact kept.2 (regionSlice_inside _ 0 32 bound (by change 32 ≤ 160; decide) p stack)
  have safeOutput : ¬ (Crypto.P256.ModMul.RISCV64.resultRegion t).Contains p := by
    rw [g.result]
    exact fun h => call.stackOutput _ ⟨kept.1, h⟩
  have resultGap := caller_outside_delta _ v.result p safeOutput
  have stackGap := caller_outside_delta _ v.stack p safeLocal
  rw [body.arithmetic.memory, writeLimbs]
  refine (writeWords_outside _ _ _ _ _ resultGap).trans ?_
  rw [saved_words]
  exact (writeWords_outside _ _ _ _ _ stackGap).trans (by rw [ScalarMul.RISCV64.reorder_memory])

theorem Invocation.saved_word {base : Addr} (call : Invocation base) {answer}
    (body : FinalRun base call.cpu answer) (i : Fin 13) :
    (afterFinal call.cpu).mem.read64 (savedBase call.cpu + BitVec.ofNat 64 (8 * i.val)) =
      call.cpu.reg (frameSlot i.val).register := by
  let s := call.cpu
  have raw : (captured s).mem = (execute (callerEnter 128) s).mem :=
    call.captured_fields.memory.trans (caller_enter_execution s 128).2.2.symm
  have kept : (captured s).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register := by
    rw [raw]
    exact caller_enter_saved s 128 i
  refine Eq.trans ?_ kept
  apply read64_eq_of_cells
  intro j
  let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  have valid : (savedRegion s).Valid := by
    rw [saved_slice]
    exact regionSlice_valid _ 160 104 call.stack.valid (by change 264 ≤ 272; decide)
  have inSaved : (savedRegion s).Contains p := by
    dsimp only [p]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply caller_region_contains_offset _ valid
    change 8 * i.val + j.val < 104
    have hi := i.isLt
    have hj := j.isLt
    omega
  have held := call.save_held p inSaved
  have localApart : ¬ (localRegion s).Contains p := by
    intro hit
    have work : (workRegion s).Valid := regionSlice_valid _ 0 160 call.stack.valid (by change 160 ≤ 272; decide)
    have localSub : regionSlice (workRegion s) 32 128 = localRegion s := by
      simp only [workRegion, localRegion, regionSlice, BitVec.add_zero]
    rw [← localSub] at hit
    exact held.2 (regionSlice_inside _ 32 128 work (by change 160 ≤ 160; decide) p hit)
  have copyGap := caller_outside_delta _ call.locals_valid p localApart
  have copied : (lowerEntry s).mem.cells p = (captured s).mem.cells p := by
    rw [call.lower_memory]
    exact writeWords_outside _ _ _ _ _ ((by decide : 64 ≤ 128).trans copyGap)
  exact (call.final_child_preserves_saves body p inSaved).trans ((call.final_from_first p held.2).trans copied)

private theorem leave_keeps (ops : List Op) (s : CPU) (r : Reg) (safe : ∀ op ∈ ops, op.target ≠ some r) :
    (execute ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    have same := op.keeps_register s r (safe op List.mem_cons_self)
    exact (ih (op.step s) (fun i h => safe i (List.mem_cons_of_mem _ h))).trans same

private def clearReturn (s : CPU) := (addr 10 0 0 2).step s

private theorem cleared (s : CPU) :
    (clearReturn s).mem = s.mem ∧ (clearReturn s).reg 2 = s.reg 2 ∧ (clearReturn s).reg 10 = 0 := by
  simp (config := {decide := true}) [clearReturn, addr, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  exact Crypto.RISCV64.reg_zero s

private theorem release_state (s : CPU) :
    execute release s = execute (callerLeave 128) (clearReturn s) := by
  simp only [release, clearReturn, execute, List.foldl_cons]

structure ReturnRun (cpu : CPU) : Prop where
  pc : (returned cpu).pc = cpu.reg 1
  stack : (returned cpu).reg 2#5 = cpu.reg 2#5
  callee : ∀ i : Fin 13, (returned cpu).reg (frameSlot i.val).register = cpu.reg (frameSlot i.val).register
  status : (returned cpu).reg 10 = 0
  memory : (returned cpu).mem = (afterFinal cpu).mem

theorem Invocation.return_run {base : Addr} (call : Invocation base) : ReturnRun call.cpu := by
  obtain ⟨_, body⟩ := call.final_run
  let start := afterFinal call.cpu
  let state := clearReturn start
  have effect : state.mem = start.mem ∧ state.reg 2#5 = start.reg 2#5 ∧ state.reg 10 = 0 := cleared start
  have eq : returned call.cpu = execute (callerLeave 128) state := release_state start
  have sp : state.reg 2#5 = (localRegion call.cpu).base := effect.2.1.trans body.stack
  have address : state.reg 2#5 + BitVec.ofNat 64 128 = savedBase call.cpu := by
    rw [sp, local_base]
    change call.cpu.reg 2 - 240#64 + 128#64 = call.cpu.reg 2 - 112#64
    bv_omega
  constructor
  · rw [eq, caller_return_pc, address, effect.1]
    have word := call.saved_word body 0
    change start.mem.read64 (savedBase call.cpu + 0#64) = call.cpu.reg 1 at word
    rw [BitVec.add_zero] at word
    rw [word]
    exact align_link _ call.alignedReturn
  · rw [eq, caller_return_stack, sp, local_base]
    exact BitVec.sub_add_cancel _ _
  · intro i
    have inList : frameSlot i.val ∈ frameSlots := by
      have checked : ∀ n : Fin 13, frameSlot n.val ∈ frameSlots := by decide +kernel
      exact checked i
    have idx : (frameSlot i.val).index = i.val := by
      have measure : ∀ n : Fin 13, (frameSlot n.val).index = n.val := by decide +kernel
      exact measure i
    rw [eq, caller_return_slot 128 state _ inList, frameSlotAddress, savedOffset, effect.1, idx,
      BitVec.ofNat_add, ← BitVec.add_assoc, address]
    exact call.saved_word body i
  · rw [eq]
    exact (leave_keeps (callerLeave 128) state 10 (by decide +kernel)).trans effect.2.2
  · exact (congrArg CPU.mem eq).trans ((caller_return_memory 128 state).trans effect.1)

end Crypto.Ed25519.ScalarReduce.RISCV64
