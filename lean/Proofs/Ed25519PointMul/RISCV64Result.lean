import Proofs.Ed25519PointMul.RISCV64Return

namespace Crypto.Ed25519.PointMul.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Ed25519.PointAdd.RISCV64 (pointAt)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode observePolyCode_length)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_mem)
open Crypto.BlsFpSqrt.ARM64.Restricted (restricted_read8)
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

def instructionBound : Nat := 1350773

structure MachineResult {base : Addr} (c : Call base) (out : CPU) : Prop where
  value : Result (scalarAt c.cpu (scalarRegion c.cpu).base) (pointAt c.cpu (inputRegion c.cpu).base)
    (pointAt out (outputRegion c.cpu).base) c.inputValid
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  status : out.reg 10#5 = 0#64
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r

theorem scalarAtStart {base : Addr} (c : Call base) :
    scalarAt c.start (scalarRegion c.cpu).base = scalarAt c.cpu (scalarRegion c.cpu).base := by
  unfold scalarAt
  congr 1
  funext i
  simp only [Call.start, view_mem, restricted_read8]

theorem finishSaved {base : Addr} (c : Call base) {initial s : CPU} (cursor : LoopBoundary c s 0)
    (saved : ∀ i : Fin 13, initial.mem.read64 (savedBase c.start + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.reg (frameSlot i.val).register)
    (frame : ∀ p, ¬(roundScratch c.cpu).Contains p → s.mem.cells p = initial.mem.cells p) :
    ∀ i : Fin 13, (copied s).mem.read64 (savedBase c.start + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.reg (frameSlot i.val).register := by
  intro i
  refine Eq.trans (Crypto.HMACSHA256.ARM64.read64_eq_of_cells _ ?_) (saved i)
  intro j
  rw [← savedAddress c, BitVec.add_assoc, ← BitVec.ofNat_add]
  let p := (savedRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val + j.val)
  have valid : (savedRegion c.cpu).Valid := Crypto.Ed25519.PointEncode.ARM64.slice_valid
    c.stack.ram.noWrap (by change _ ≤ 1248; decide) (by decide)
  have hit : (savedRegion c.cpu).Contains p :=
    caller_region_contains_offset _ valid _ (by have := i.isLt; have := j.isLt; change _ < 104; omega)
  have apart : ¬(roundScratch c.cpu).Contains p := fun other =>
    c.separated (a := 1136) (m := 104) (b := 0) (n := 1008) (by decide) (by decide) (by decide)
      (by decide) (by decide) _ ⟨hit, other⟩
  have outside : ¬(outputRegion c.cpu).Contains p := fun other =>
    c.stackOutput p ⟨c.sliceContained (off := 1136) (len := 104) (by decide) (by decide) hit, other⟩
  exact (copiedFrame c cursor p outside).trans (frame p apart)

theorem serialResult {base : Addr} (c : Call base) :
    ∃ out events, Trace base c.cpu c.start events out ∧ events.length ≤ instructionBound ∧ MachineResult c out := by
  have first := startReplay c
  have refinement := prefix_initial (scalar := scalarAt c.start (scalarRegion c.cpu).base)
    c.inputValid (show Crypto.Ed25519.PointEncode.WellFormed (pointAt (pointMulEntry c.start) (accumulatorRegion c.cpu).base) by rw [first.neutral]; exact neutralValid)
    (by rw [first.neutral]; exact neutralAffine)
  obtain ⟨t, middle, loop, bound, cursor, value, frame, platform⟩ :=
    loopReplay c 256 (by decide) first.path first.cursor first.snapshot refinement
  have beforeOutput := first.path.append loop
  have tail := copyReplay c beforeOutput cursor
  have exit := returnReplay c beforeOutput cursor
  have post := returnEffect c cursor (finishSaved c cursor first.saved frame)
  have word : pointAt (returned (copied t)) (outputRegion c.cpu).base =
      pointAt t (accumulatorRegion c.cpu).base := by
    unfold pointAt
    rw [post.memory]
    exact copiedValue c cursor
  rw [scalarAtStart c, ← word] at value
  exact ⟨_, _, beforeOutput.append (tail.append exit), by
    simp only [List.length_append, first.count, observePolyCode_length]
    change 69 + middle.length + (33 + 15) ≤ instructionBound
    unfold instructionBound
    omega, ⟨value, post.pc, post.stack, post.status, post.saved, fun r h => by
      refine (post.platform r h).trans (Eq.trans ?_ ((platform r h).trans (first.platform r h)))
      rcases h with rfl | rfl
      · exact Crypto.Poly1305.RISCV64.execute_keeps_register outputCode t 3#5 (by decide +kernel)
      · exact Crypto.Poly1305.RISCV64.execute_keeps_register outputCode t 4#5 (by decide +kernel)⟩⟩

#print axioms serialResult

end Crypto.Ed25519.PointMul.RISCV64

