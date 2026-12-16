import Proofs.KzgEvalToCoeff.RISCVReversalRun

set_option autoImplicit false

namespace Crypto.Kzg.EvalToCoeff.RISCV64

open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.RISCV64 (enteredFrame enteredFrame_slot frameSlot)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Kzg.Domain.Qualified.Borrowing (read_byte_of_cell)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (stackArea)

section
variable {base : Addr} {s start mid entry reversed : CPU} {c : Invocation base s} {env : Environment base s}
  {firstEvents rootEvents callEvents bitEvents : List (List Access)} {m mRoot mCall mBit : Machine}
  (first : FirstCall c env firstEvents m start) (root : RootsRun c env firstEvents m start rootEvents mRoot mid)
  (second : SecondCall (mid := mid) c env (firstEvents.length + rootEvents.length) mRoot callEvents mCall entry)
  (bit : ReversalRun first root second bitEvents mBit reversed)

theorem Invocation.saves_valid (c : Invocation base s) : (saves s).Valid :=
  regionSlice_valid _ _ _ c.frame_valid (by change 480 + 112 ≤ 592; decide)

theorem Invocation.saves_inside (c : Invocation base s) (p : Addr) (hit : (saves s).Contains p) :
    (frame s).Contains p := regionSlice_inside _ _ _ c.frame_valid (by change 480 + 112 ≤ 592; decide) p hit

private theorem root_stack_partition (base : Addr) (s : CPU) : stackArea (rootEntry base s) = Crypto.HMACSHA256.regionSlice (frame s) 0 480 := by
  unfold stackArea
  rw [root_entry_stack, frame, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.reg 2#5 - 112#64 - 480#64, 480⟩ : Crypto.Baseline.Region) = ⟨s.reg 2#5 - 592#64, 480⟩
  rw [BitVec.sub_sub]
  rfl

include first root second bit in
theorem ReversalRun.saved_cells (p : Addr) (hit : (saves s).Contains p) :
    reversed.mem.cells p = (rootEntry base s).mem.cells p := by
  have inFrame := c.saves_inside p hit
  have notTable : ¬(table s).Contains p := fun dest => c.stackTable p ⟨inFrame, dest⟩
  have held : (scope base s).protected p := .inr (.inl inFrame)
  have noChild : ¬(rootScope base s).exclusive p := by
    intro used
    rcases used with onStack | dest
    · change (stackArea (rootEntry base s)).Contains p at onStack
      rw [root_stack_partition base s] at onStack
      exact (regionSlices_disjoint (frame s) 0 480 480 112 c.frame_valid
        (by decide) (by change 592 ≤ 592; decide)) p ⟨onStack, hit⟩
    · exact notTable (root_table base s ▸ dest)
  exact (bit.kept p held (fun data => c.stackPoly p ⟨inFrame,data⟩)).trans ((second.cell_eq root p held).trans
    ((root.kept p held noChild).trans (first.agreement.memory p held).symm))

include first root second bit in
set_option maxHeartbeats 1200000 in
theorem ReversalRun.saved_word (i : Fin 13) :
    reversed.mem.read64 (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.reg (frameSlot i.val).register := by
  have cells : reversed.mem.read64 ((saves s).base + BitVec.ofNat 64 (8 * i.val)) =
      (rootEntry base s).mem.read64 ((saves s).base + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact bit.saved_cells first root second _ (caller_region_contains_offset _ c.saves_valid _ (by
      change 8 * i.val + j.val < 112
      have := i.isLt
      have := j.isLt
      omega))
  rw [saves_base] at cells
  refine cells.trans ?_
  have mem : (rootEntry base s).mem = (framed 0 s).mem := rfl
  rw [mem, (entered_frame_matches s).1]
  have word := enteredFrame_slot .key s i
  simp only [Crypto.HMACSHA256.RISCV64.HmacRoutine.frameSize, Crypto.HMACSHA256.RISCV64.HmacRoutine.savedOffset, Nat.zero_add] at word
  exact word

include first root second bit in
theorem ReversalRun.save_readable (p : Addr) (inside : (saves s).Contains p) :
    reversed.mem.canRead p 1 = true := by
  have kept := bit.saved_cells first root second p inside
  refine (read_byte_of_cell kept).trans ?_
  have mem : (rootEntry base s).mem = (framed 0 s).mem := rfl
  rw [mem, (entered_frame_matches s).1, Crypto.HMACSHA256.RISCV64.enteredFrame_memory]
  exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ (c.stackRead p (c.saves_inside p inside))

include first root second bit in
theorem ReversalRun.arguments :
    reversed.pc = base + 70#64 ∧ reversed.reg 2#5 = s.reg 2#5 - 112#64 := by
  have stack : (2#5 : Reg) ∈ Crypto.KzgBitReversal.RISCV64.savedRegs := by decide
  exact ⟨bit.result.returns.trans ((second.register_eq 1#5).trans (reversal_entry_edge root.middle_arguments.1).2.1),
    (bit.result.saved _ stack).trans ((second.register_eq 2#5).trans
      ((reversal_entry_arguments base mid).1.trans root.middle_arguments.2.1))⟩

end
end Crypto.Kzg.EvalToCoeff.RISCV64
