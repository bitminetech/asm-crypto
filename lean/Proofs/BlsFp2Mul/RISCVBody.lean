import Proofs.BlsFp2Mul.RISCVStep
import Proofs.BlsFp2Mul.RISCVWrapperFrame

namespace Crypto.BlsFp2Mul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Poly1305.RISCV64 (savedBase)

def bodyOffset : Nat → Nat
  | 0 => 34
  | 1 => 44
  | 2 => 58
  | 3 => 70
  | 4 => 82
  | 5 => 92
  | 6 => 102
  | 7 => 112
  | _ => 122

def bodyState (s : CPU) : Nat → CPU
  | 0 => runDecoded savePointers s
  | n+1 => if h : n < 8 then executeSite (siteAt ⟨n,h⟩) (bodyState s n) else bodyState s n

def bodyEvents (s : CPU) : Nat → List (List Access)
  | 0 => Crypto.AES128CTR.RISCV64.observations savePointers s
  | n+1 => if h : n < 8 then bodyEvents s n ++ siteEvents (siteAt ⟨n,h⟩) (bodyState s n) else bodyEvents s n

theorem body_pc (s : CPU) (i : Fin 8) :
    prepareOffset (siteAt i) = bodyOffset i.val ∧ resumeAddr (siteAt i) s = s.pc + BitVec.ofNat 64 (bodyOffset (i.val+1)) := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;> exact ⟨rfl, rfl⟩

theorem early_site (i : Fin 8) (early : i.val < 7) : siteAt i ≠ .realDifference := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;> decide +revert

theorem frame_base (s : CPU) : (parentSpill s).base = savedBase s := by
  change s.reg 2 - 384#64 + 272#64 = s.reg 2 - 112#64
  bv_omega

theorem parent_valid {base : Addr} (c : Invocation base) : (parentSpill c.cpu).Valid :=
  slice_valid _ _ _ c.stackValid (by change 272+104 ≤ 384; decide) (by decide)

theorem inside_parent {base : Addr} (c : Invocation base) {p : Addr} :
    (parentSpill c.cpu).Contains p → (stack c.cpu).Contains p :=
  slice_inside _ _ _ c.stackValid (by change 272+104 ≤ 384; decide) (by decide) _

private theorem child_does_not_touch_parent {base : Addr} (c : Invocation base) (p : Addr)
    (saved : (parentSpill c.cpu).Contains p) : ¬(childSpill c.cpu).Contains p := by
  intro hit
  apply slices_disjoint (stack c.cpu) 0 80 272 104 c.stackValid (by decide)
    (by change 272+104 ≤ 384; decide) (by decide) (by decide) p
  exact ⟨by rwa [child_region] at hit, saved⟩

private theorem destinations_dont_touch_parent {base : Addr} (c : Invocation base) (site : CallSite)
    (p : Addr) (saved : (parentSpill c.cpu).Contains p) :
    ¬ (fieldRegion ((layout c.cpu).resolve site.arguments.destination)).Contains p := by
  have work : ¬ (wrapperSlot c.cpu).Contains p := by
    intro touched
    apply slices_disjoint (stack c.cpu) 80 192 272 104 c.stackValid (by decide)
      (by change 272+104 ≤ 384; decide) (by decide) (by decide) p
    exact ⟨by rwa [wrapper_region] at touched, saved⟩
  have slot (i : Fin 4) (touched : (fieldRegion (slotAddress (layout c.cpu) i)).Contains p) : False :=
    work (slot_inside (layout_valid c) i _ touched)
  cases site
  · exact slot 0
  · exact slot 1
  · exact slot 2
  · exact slot 3
  · exact slot 2
  · exact slot 2
  · exact slot 2
  · intro touched
    exact c.stackSepResult _ ⟨inside_parent c saved, coeff_inside _ c.resultValid 0 _ touched⟩

private theorem captured_inputs {base : Addr} (c : Invocation base) (p : Addr)
    (valid : (pairRegion p).Valid) (apart : (stack c.cpu).Disjoint (pairRegion p)) :
    coeffs (bodyState c.cpu 0).mem p = coeffs c.cpu.mem p := by
  have low (i : Fin 2) : readWords (bodyState c.cpu 0).mem (coefficientAddress p i) =
      readWords c.cpu.mem (coefficientAddress p i) := by
    apply read_field_agree _ (coeff_valid _ valid i)
    intro q inside
    have saved : ¬ (parentSpill c.cpu).Contains q := fun hit =>
      apart q ⟨inside_parent c hit, coeff_inside _ valid i _ inside⟩
    have outside := caller_outside_delta _ (parent_valid c) q saved
    rw [frame_base] at outside
    change (runDecoded savePointers c.cpu).mem.cells q = _
    rw [(capture c.cpu).memory, spillMemory]
    exact writeWords_outside _ _ _ _ _ outside
  have first : readWords (bodyState c.cpu 0).mem p = readWords c.cpu.mem p := by
    simpa [coefficientAddress] using low 0
  exact congrArg₂ Coefficients.mk first (low 1)

structure BodyFacts (s out : CPU) (n : Nat) : Prop where
  pointers : Pointers s out
  pc : out.pc = s.pc + BitVec.ofNat 64 (bodyOffset n)
  values : currentSlots out.mem (layout s) =
    prefixSlots (coeffs s.mem (layout s).left) (coeffs s.mem (layout s).right)
      (currentSlots (bodyState s 0).mem (layout s)) n
  inputs : n < 8 → coeffs out.mem (layout s).left = coeffs s.mem (layout s).left ∧
    coeffs out.mem (layout s).right = coeffs s.mem (layout s).right
  saved : ∀ p, (parentSpill s).Contains p → out.mem.cells p = (spillMemory s).cells p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 11000000 in
theorem body_run {base : Addr} (c : Invocation base) (n : Nat) (limit : n ≤ 8) :
    Path c.cpu c.cpu (bodyEvents c.cpu n) (bodyState c.cpu n) ∧ BodyFacts c.cpu (bodyState c.cpu n) n := by
  induction n with
  | zero =>
    refine ⟨enter_wrapper c.cpu c.placed c.grants, ⟨from_capture _, (capture c.cpu).pc, rfl, ?_, ?_⟩⟩
    · intro _
      exact ⟨captured_inputs c _ c.leftValid c.stackSepLeft, captured_inputs c _ c.rightValid c.stackSepRight⟩
    · intro p _
      change (runDecoded savePointers c.cpu).mem.cells p = _
      rw [(capture c.cpu).memory]
  | succ n ih =>
    have fits : n < 8 := by omega
    let i : Fin 8 := ⟨n, fits⟩
    let curr := bodyState c.cpu n
    let site := siteAt i
    obtain ⟨before, facts⟩ := ih (by omega)
    have ptrs : Pointers c.cpu curr := facts.pointers
    have values : currentSlots curr.mem (layout c.cpu) = _ := facts.values
    have inputs := facts.inputs fits
    have oldPC : curr.pc = c.cpu.pc + BitVec.ofNat 64 (bodyOffset n) := facts.pc
    have pc : curr.pc = c.cpu.pc + BitVec.ofNat 64 (prepareOffset site) := by
      rw [oldPC]
      exact congrArg (fun off => c.cpu.pc + BitVec.ofNat 64 off) (body_pc c.cpu i).1.symm
    have can := operands_canonical (coeffs c.cpu.mem (layout c.cpu).left)
      (coeffs c.cpu.mem (layout c.cpu).right) (currentSlots (bodyState c.cpu 0).mem (layout c.cpu))
      c.leftCanonical c.rightCanonical i
    have loans := operands_match (layout c.cpu) curr.mem site
    have inputLeft : coeffs curr.mem (layout c.cpu).left = coeffs c.cpu.mem (layout c.cpu).left := inputs.1
    have inputRight : coeffs curr.mem (layout c.cpu).right = coeffs c.cpu.mem (layout c.cpu).right := inputs.2
    have leftBound : fieldValue curr.mem ((layout c.cpu).resolve site.arguments.left) < Crypto.BlsFpNeg.modulus := by
      rw [loans.1, inputLeft, inputRight, values]
      exact can.1
    have rightBound : fieldValue curr.mem ((layout c.cpu).resolve site.arguments.right) < Crypto.BlsFpNeg.modulus := by
      rw [loans.2, inputLeft, inputRight, values]
      exact can.2
    obtain ⟨native, summary⟩ := run_site c before site ptrs pc leftBound rightBound
    have target : bodyState c.cpu (n+1) = executeSite site curr := by
      rw [bodyState, dif_pos fits]
    rw [target, bodyEvents, dif_pos fits]
    refine ⟨before.append native, ⟨summary.pointers,
      summary.pc.trans (body_pc c.cpu i).2, ?_, ?_, ?_⟩⟩
    · rw [summary.values, inputLeft, inputRight, values]
      exact (prefix_site _ _ _ i).symm
    · intro remains
      obtain ⟨left, right⟩ := summary.inputs (early_site i (show n < 7 by omega))
      exact ⟨left.trans inputLeft, right.trans inputRight⟩
    · intro p saved
      exact (summary.frame p (child_does_not_touch_parent c p saved)
        (destinations_dont_touch_parent c site p saved)).trans (facts.saved p saved)

end Crypto.BlsFp2Mul.RISCV64
