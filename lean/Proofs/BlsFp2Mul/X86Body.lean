import Proofs.BlsFp2Mul.X86Step
import Proofs.BlsFp2Mul.X86WrapperFrame

namespace Crypto.BlsFp2Mul.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (observations)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.HMACSHA256.X86_64 (frame_saved_outside frame_saved_memory)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFp12Conjugate (slices_disjoint)

def bodyOffset : Nat → Nat
  | 0 => 26
  | 1 => 43
  | 2 => 62
  | 3 => 80
  | 4 => 102
  | 5 => 125
  | 6 => 144
  | 7 => 164
  | _ => 181

def bodyState (s : Cpu) : Nat → Cpu
  | 0 => execute savePointers s
  | n+1 => if h : n < 8 then executeSite (siteAt ⟨n,h⟩) s (bodyState s n) else bodyState s n

theorem body_pc (s : Cpu) (i : Fin 8) :
    CallSite.prepareOffset (siteAt i) = bodyOffset i.val ∧
      x86Resume (siteAt i) s.rip = s.rip + BitVec.ofNat 64 (bodyOffset (i.val + 1)) := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;> exact ⟨rfl, rfl⟩

theorem early_site (i : Fin 8) (early : i.val < 7) : siteAt i ≠ .realDifference := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;> decide +revert

private theorem child_does_not_touch_parent {base : Val} (c : Invocation base) (p : Val)
    (saved : (parentSpill c.cpu).Contains p) : ¬(childSpill c.cpu).Contains p := by
  intro hit
  apply slices_disjoint (stackRegion c.cpu) 0 64 264 48 c.stackValid (by decide)
    (by change 264 + 48 ≤ 312; decide) (by decide) (by decide) p
  exact ⟨by rwa [child_region] at hit, saved⟩

private theorem destinations_dont_touch_parent {base : Val} (c : Invocation base) (site : CallSite)
    (p : Val) (saved : (parentSpill c.cpu).Contains p) :
    ¬ (fieldRegion ((layout c.cpu).resolve site.arguments.destination)).Contains p := by
  have work : ¬ (wrapperSlot c.cpu).Contains p := by
    intro touched
    apply slices_disjoint (stackRegion c.cpu) 64 192 264 48 c.stackValid (by decide)
      (by change 264 + 48 ≤ 312; decide) (by decide) (by decide) p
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
    exact c.stackOutput _ ⟨inside_parent c saved, coeff_inside _ c.outputValid 0 _ touched⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem captured_inputs {base : Val} (c : Invocation base) (p : Val)
    (valid : (pairRegion p).Valid) (apart : (stackRegion c.cpu).Disjoint (pairRegion p)) :
    coeffs (byteView (bodyState c.cpu 0).mem) p = coeffs (byteView c.cpu.mem) p := by
  have low (i : Fin 2) : readWords (byteView (bodyState c.cpu 0).mem) (coefficientAddress p i) =
      readWords (byteView c.cpu.mem) (coefficientAddress p i) := by
    apply read_field_agree _ (coeff_valid _ valid i)
    intro q inside
    have saved : ¬ (parentSpill c.cpu).Contains q := fun hit =>
      apart q ⟨inside_parent c hit, coeff_inside _ valid i _ inside⟩
    have outside := caller_outside_delta _ (parent_valid c) q saved
    rw [frame_base] at outside
    change (byteView (execute savePointers c.cpu).mem).cells q = _
    rw [capture_memory _ c.live]
    have same := frame_saved_outside .entry c.cpu q outside
    rw [frame_saved_memory] at same
    change some (none, (Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6).read q) =
      some (none, c.cpu.mem.read q)
    rw [same]
  have first : readWords (byteView (bodyState c.cpu 0).mem) p = readWords (byteView c.cpu.mem) p := by
    simpa [coefficientAddress] using low 0
  exact congrArg₂ Coefficients.mk first (low 1)

structure BodyFacts (s out : Cpu) (n : Nat) : Prop where
  pointers : Pointers s out
  pc : out.rip = s.rip + BitVec.ofNat 64 (bodyOffset n)
  live : out.ms = none
  values : currentSlots (byteView out.mem) (layout s) =
    prefixSlots (coeffs (byteView s.mem) (layout s).left) (coeffs (byteView s.mem) (layout s).right)
      (currentSlots (byteView (bodyState s 0).mem) (layout s)) n
  inputs : n < 8 → coeffs (byteView out.mem) (layout s).left = coeffs (byteView s.mem) (layout s).left ∧
    coeffs (byteView out.mem) (layout s).right = coeffs (byteView s.mem) (layout s).right
  saved : ∀ p, (parentSpill s).Contains p → (byteView out.mem).cells p = (spillMemory s).cells p

inductive BodyObservation (start : Cpu) (authority : Authority) : Nat → List Event → Prop where
  | entry : BodyObservation start authority 0 (observations savePointers start)
  | site {n : Nat} (fits : n < 8) {before tail : List Event}
      (prior : BodyObservation start authority n before)
      (last : SiteObservation (siteAt ⟨n, fits⟩) start (bodyState start n) authority tail) :
      BodyObservation start authority (n + 1) (before ++ tail)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 11000000 in
theorem body_run {base : Val} (c : Invocation base) (n : Nat) (limit : n ≤ 8) :
    ∃ events, Path c.cpu c.authority c.cpu events (bodyState c.cpu n) ∧
      BodyFacts c.cpu (bodyState c.cpu n) n ∧ BodyObservation c.cpu c.authority n events := by
  induction n with
  | zero =>
    have path := enter_wrapper c
    refine ⟨_, path, ⟨from_capture _ c.live, capture_pc _ c.live, capture_live _ c.live, rfl, ?_, ?_⟩, .entry⟩
    · intro _
      exact ⟨captured_inputs c _ c.leftValid c.stackLeft, captured_inputs c _ c.rightValid c.stackRight⟩
    · intro p _
      change (byteView (execute savePointers c.cpu).mem).cells p = _
      rw [capture_memory _ c.live]
  | succ n ih =>
    have fits : n < 8 := by omega
    let i : Fin 8 := ⟨n, fits⟩
    let curr := bodyState c.cpu n
    let site := siteAt i
    obtain ⟨_, before, facts, prior⟩ := ih (by omega)
    have ptrs : Pointers c.cpu curr := facts.pointers
    have values : currentSlots (byteView curr.mem) (layout c.cpu) = _ := facts.values
    have inputs := facts.inputs fits
    have oldPC : curr.rip = c.cpu.rip + BitVec.ofNat 64 (bodyOffset n) := facts.pc
    have pc : curr.rip = c.cpu.rip + BitVec.ofNat 64 (CallSite.prepareOffset site) := by
      rw [oldPC]
      exact congrArg (fun off => c.cpu.rip + BitVec.ofNat 64 off) (body_pc c.cpu i).1.symm
    have can := operands_canonical (coeffs (byteView c.cpu.mem) (layout c.cpu).left)
      (coeffs (byteView c.cpu.mem) (layout c.cpu).right) (currentSlots (byteView (bodyState c.cpu 0).mem) (layout c.cpu))
      c.leftCanonical c.rightCanonical i
    have loans := operands_match (layout c.cpu) (byteView curr.mem) site
    have inputLeft : coeffs (byteView curr.mem) (layout c.cpu).left = coeffs (byteView c.cpu.mem) (layout c.cpu).left := inputs.1
    have inputRight : coeffs (byteView curr.mem) (layout c.cpu).right = coeffs (byteView c.cpu.mem) (layout c.cpu).right := inputs.2
    have leftBound : fieldValue (byteView curr.mem) ((layout c.cpu).resolve site.arguments.left) < Crypto.BlsFpNeg.modulus := by
      rw [loans.1, inputLeft, inputRight, values]
      exact can.1
    have rightBound : fieldValue (byteView curr.mem) ((layout c.cpu).resolve site.arguments.right) < Crypto.BlsFpNeg.modulus := by
      rw [loans.2, inputLeft, inputRight, values]
      exact can.2
    obtain ⟨_, native, summary, side⟩ := run_site c before site ptrs pc facts.live leftBound rightBound
    have target : bodyState c.cpu (n+1) = executeSite site c.cpu curr := by
      rw [bodyState, dif_pos fits]
    rw [target]
    refine ⟨_, before.append native, ⟨summary.pointers,
      summary.pc.trans (body_pc c.cpu i).2, summary.live, ?_, ?_, ?_⟩, .site fits prior side⟩
    · rw [summary.values, inputLeft, inputRight, values]
      exact (prefix_site _ _ _ i).symm
    · intro remains
      obtain ⟨left, right⟩ := summary.inputs (early_site i (show n < 7 by omega))
      exact ⟨left.trans inputLeft, right.trans inputRight⟩
    · intro p saved
      exact (summary.frame p (child_does_not_touch_parent c p saved)
        (destinations_dont_touch_parent c site p saved)).trans (facts.saved p saved)

end Crypto.BlsFp2Mul.X86_64
