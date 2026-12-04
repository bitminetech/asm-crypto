import Proofs.X25519.RISCV64AffineBody
import Proofs.X25519.RISCV64Return
import Proofs.X25519.RISCV64OutputReplay

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.Baseline (Region)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.X25519.Invert.ARM64 (readWords_of_cells storeWords_eq)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.RISCV64 (aligned_link)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Ed25519.Freeze.RISCV64 (outputWords)

structure NativeResult {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  value : (s.reg 10, (destinationWords c.cpu s).bytes) =
    let expected := referenceResult (scalarWords c.cpu).bytes (coordinateWords c.cpu).bytes
      (destinationWords c.cpu c.cpu).bytes
    (BitVec.ofNat 64 expected.1.code, expected.2)
  pc : s.pc = c.cpu.reg 1
  sp : s.reg 2 = c.cpu.reg 2
  saved : ∀ j : Fin 13, s.reg savedRegs[j.val]! = c.cpu.reg savedRegs[j.val]!
  outside : ∀ p, ¬(allocation c.cpu).Contains p → ¬(outputRegion c.cpu).Contains p →
    s.mem.cells p = c.cpu.mem.cells p

structure Invocation.BodyReady {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  entry : s.pc = base + 616#64
  stack : s.reg 2 = (entered c.cpu).reg 2
  output : s.reg 18 = c.cpu.reg 12
  coordinate : EthLib.Base.ByteOrder.ofLE (outputWords s).bytes =
    sharedCoordinate (scalarWords c.cpu).bytes (coordinateWords c.cpu).bytes
  frame : ∀ p, ¬(inverseArea ((entered c.cpu).reg 2)).Contains p →
    s.mem.cells p = (entered c.cpu).mem.cells p

theorem Invocation.body_ready {base : Addr} (c : Invocation base) {s : CPU}
    (body : AffineBody base (fullInput c.cpu) s (scalarWords c.cpu).bytes (coordinateWords c.cpu).bytes) :
    c.BodyReady s := by
  refine ⟨body.pc, body.stack.trans c.input_stack, body.destination.trans c.input_dst, body.coordinate, ?_⟩
  intro p off
  have preserved := body.frame p (by rwa [c.input_stack])
  have outside : ¬(⟨(entered c.cpu).reg 2, 512⟩ : Region).Contains p := by
    intro found
    apply off
    let frame := inverseArea ((entered c.cpu).reg 2)
    have place : (⟨(entered c.cpu).reg 2, 512⟩ : Region) = regionSlice frame 240 512 := by
      unfold frame regionSlice inverseArea
      rw [show (entered c.cpu).reg 2 - 240#64 + 240#64 = (entered c.cpu).reg 2 from BitVec.sub_add_cancel _ _]
    rw [place] at found
    exact regionSlice_inside frame 240 512 c.inverse_area.valid (by change 240 + 512 ≤ 752; decide) p found
  exact preserved.trans (inputs_frame _ c.entered_layout p outside)

private theorem output_frames (s : CPU) (p : Addr) (absent : 32 ≤ (p - s.reg 18).toNat) :
    (finishOutput s).mem.cells p = s.mem.cells p := by
  rw [(finishOutput_effect s).1]
  by_cases empty : zeroProbe (outputWords s) = 0#64
  · rw [if_pos empty]
  · rw [if_neg empty]
    change (storeWords s.mem (s.reg 18) (outputWords s)).cells p = _
    rw [storeWords_eq]
    exact writeWords_outside _ _ _ _ _ absent

theorem Invocation.BodyReady.after {base : Addr} {c : Invocation base} {s : CPU} (r : c.BodyReady s) :
    (finishOutput s).pc = base + 652#64 ∧ (finishOutput s).reg 2 = (entered c.cpu).reg 2 := by
  obtain ⟨_, _, sp, pc⟩ := finishOutput_effect s
  refine ⟨?_, sp.trans r.stack⟩
  rw [pc, r.entry, BitVec.add_assoc]
  rfl

theorem Invocation.BodyReady.refines {base : Addr} {c : Invocation base} {s : CPU} (r : c.BodyReady s) :
    NativeResult c (returned (finishOutput s)) := by
  let out := finishOutput s
  have noMain (p : Addr) (outside : ¬(allocation c.cpu).Contains p) :
      s.mem.cells p = c.cpu.mem.cells p := by
    have bodyOutside : ¬(inverseArea ((entered c.cpu).reg 2)).Contains p := by
      rw [c.local_region]
      exact fun h => outside (regionSlice_inside _ 0 752 c.allocationValid (by change 0 + 752 ≤ 864; decide) p h)
    exact (r.frame _ bodyOutside).trans (c.pushed_frame p outside)
  have noOutput (p : Addr) (away : ¬(outputRegion c.cpu).Contains p) : out.mem.cells p = s.mem.cells p := by
    apply output_frames
    rw [r.output]
    exact caller_outside_delta _ c.outputValid p away
  have before : readWords s.mem (s.reg 18) = destinationWords c.cpu c.cpu := by
    unfold destinationWords
    rw [r.output]
    apply readWords_of_cells
    intro j hj
    exact noMain _ (fun h => c.outputApart _ ⟨h, caller_region_contains_offset _ c.outputValid j hj⟩)
  have output := output_contract s r.coordinate
  dsimp only at output
  rw [before, r.output] at output
  have words (j : Fin 13) :
      out.mem.read64 (out.reg 2 + BitVec.ofNat 64 (512 + 8 * j.val)) = c.cpu.reg savedRegs[j.val]! := by
    rw [r.after.2, c.local_base]
    let frame := allocation c.cpu
    let saved := regionSlice frame 752 104
    have addr : frame.base + 240#64 + BitVec.ofNat 64 (512 + 8 * j.val) =
        saved.base + BitVec.ofNat 64 (8 * j.val) := by
      unfold saved regionSlice
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc frame.base 240#64]
      rfl
    rw [addr]
    have exactSaved : (entered c.cpu).mem =
        Crypto.HMACSHA256.ARM64.writeWords c.cpu.mem saved.base (fun i => c.cpu.reg savedRegs[i]!) 13 := by
      rw [(entered_frame c.cpu).memory]
      unfold saved frame pushed regionSlice allocation Crypto.HMACSHA256.stackRegion
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [← writeWords_word c.cpu.mem saved.base (fun i => c.cpu.reg savedRegs[i]!) 13 j.val j.isLt (by decide), ← exactSaved]
    apply read64_eq_of_cells
    intro i
    let p := saved.base + BitVec.ofNat 64 (8 * j.val) + BitVec.ofNat 64 i.val
    have fit : 8 * j.val + i.val < 104 := by have := j.isLt; have := i.isLt; omega
    have savedValid := regionSlice_valid frame 752 104 c.allocationValid (by change 752 + 104 ≤ 864; decide)
    have within : saved.Contains p := by
      unfold p
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ savedValid _ fit
    have stack : frame.Contains p := regionSlice_inside frame 752 104 c.allocationValid (by change 752 + 104 ≤ 864; decide) p within
    have offBody : ¬(inverseArea ((entered c.cpu).reg 2)).Contains p := by
      rw [c.local_region]
      exact fun h => regionSlices_disjoint frame 0 752 752 104 c.allocationValid (by decide) (by change 752 + 104 ≤ 864; decide) p ⟨h, within⟩
    exact (noOutput p (fun h => c.outputApart _ ⟨stack, h⟩)).trans (r.frame p offBody)
  obtain ⟨pc, sp, status, mem, saved⟩ := returned_effect out
  have zero : out.mem.read64 (out.reg 2 + 512#64) = c.cpu.reg 1 := words ⟨0, by decide⟩
  refine ⟨?_, ?_, ?_, fun j => (saved j).trans (words j), ?_⟩
  · unfold destinationWords
    rw [status, mem]
    exact output
  · rw [pc, zero]
    exact aligned_link _ c.returnAligned
  · rw [sp, r.after.2, (entered_frame c.cpu).stack, BitVec.sub_add_cancel]
  · intro p noStack noDest
    rw [mem]
    exact (noOutput p noDest).trans (noMain p noStack)

end Crypto.X25519.Ladder.RISCV64
