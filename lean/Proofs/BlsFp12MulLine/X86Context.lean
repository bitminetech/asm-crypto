import Proofs.BlsFp12MulLine.X86Binary

namespace Crypto.BlsFp12MulLine.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFp12Mul (whole coefficientAt coefficient_inside coefficient_valid)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (fp2Region)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (words_agree)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem byte_from_cells {m n : Mem} {p : Val}
    (a : (byteView m).cells p = (byteView n).cells p) :
    m.read p = n.read p := by
  simpa only [byteView, Arm64.Memory.ofFn, Option.some.injEq, Prod.mk.injEq, true_and] using a

theorem Placed.of_cells {s before after : Cpu} {a : Authority} (h : Placed s before a)
    (valid : ∀ i : Image, (text s i).Valid)
    (unchanged : ∀ i p, (text s i).Contains p → (byteView after.mem).cells p = (byteView before.mem).cells p) :
    Placed s after a := by
  refine ⟨?_, h.exec⟩
  intro image i within
  have keep := unchanged image _ (caller_region_contains_offset _ (valid image) _ within)
  exact (congrArg UInt8.ofBitVec (byte_from_cells keep)).trans (h.image image i within)

theorem Context.of_cells {base : Val} (c : Invocation base) {s t : Cpu} (h : Context c.cpu s)
    (unchanged : ∀ p, (pool c.cpu).Contains p → (byteView t.mem).cells p = (byteView s.mem).cells p) :
    Context c.cpu t := by
  refine ⟨?_, ?_⟩
  · rw [← h.modulus]
    apply words_agree _ _
    · have h := c.poolValid
      change (pool c.cpu).base.toNat + 56 ≤ 2^64 at h
      change (pool c.cpu).base.toNat + 48 ≤ 2^64
      omega
    · intro p inside
      apply unchanged
      change (pool c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (pool c.cpu).base.toNat + 48 at inside
      change (pool c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (pool c.cpu).base.toNat + 56
      exact ⟨inside.1, by have := inside.2; omega⟩
  · rw [← h.inverse, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact unchanged _ (caller_region_contains_offset _ c.poolValid _ (by change _ < 56; have := j.isLt; omega))

theorem site_output_held {base : Val} (c : Invocation base) (site : Site) (p : Val) :
    (site.outputRegion (layout c.cpu)).Contains p →
      (stack c.cpu).Contains p ∨ (layout c.cpu).stateRegion.Contains p := by
  cases site with
  | fp2 d op => exact output_held c d p
  | fp6 d op => exact wide_held c d p

theorem site_output_cover {base : Val} (c : Invocation base) (site : Site) (p : Val) :
    (site.outputRegion (layout c.cpu)).Contains p →
      (layout c.cpu).workRegion.Contains p ∨ (layout c.cpu).stateRegion.Contains p := by
  intro hit
  cases site with
  | fp2 d op =>
    have held := (Operand.writable d).inside (valid_layout c) p hit
    cases d with
    | accumulator i => exact .inr held
    | scratch i => exact .inl held
  | fp6 d op =>
    have held := d.inside (valid_layout c) p hit
    cases d with
    | accumulator i => exact .inr held
    | scratch i => exact .inl held

theorem Context.after_step {base : Val} (c : Invocation base) {s t : Cpu} {site : Site}
    (h : Context c.cpu s) (step : Step (layout c.cpu) site (byteView s.mem) (byteView t.mem)) :
    Context c.cpu t := by
  apply Context.of_cells c h
  intro p inPool
  apply step.frame p (fun x => c.stackPool p ⟨child_inside c p x, inPool⟩)
  intro touch
  exact (site_output_held c site p touch).elim
    (fun stackHit => c.stackPool p ⟨stackHit, inPool⟩) (fun outHit => c.statePool p ⟨outHit, inPool⟩)

theorem Placed.after_step {base : Val} (c : Invocation base) {s t : Cpu} {site : Site}
    (h : Placed c.cpu s c.authority) (step : Step (layout c.cpu) site (byteView s.mem) (byteView t.mem)) :
    Placed c.cpu t c.authority := by
  apply h.of_cells c.codeValid
  intro i p held
  apply step.frame p (fun x => c.stackCode i p ⟨child_inside c p x, held⟩)
  intro touch
  exact (site_output_held c site p touch).elim
    (fun stackHit => c.stackCode i p ⟨stackHit, held⟩) (fun outHit => c.stateCode i p ⟨outHit, held⟩)

theorem call_outside {base : Val} (c : Invocation base) {s args child : Cpu} {site : Site} {off : Nat}
    {events : List Event} (call : Dispatched c.cpu s args child site off c.authority events)
    (p : Val) (away : ¬(layout c.cpu).child.Contains p) :
    (byteView child.mem).cells p = (byteView s.mem).cells p := by
  have location := child_link_eq c call.entry.stack
  have valid : (⟨child.regs.get .rsp, 8⟩ : Region).Valid := location.symm ▸ short_link_valid c
  have covered : ¬(⟨child.regs.get .rsp, 8⟩ : Region).Contains p :=
    fun hit => away (child_link_inside c p (location ▸ hit))
  have changed := Crypto.HMACSHA256.X86_64.store64_outside s.mem (child.regs.get .rsp)
    (resume off c.cpu.rip) p (Crypto.ARM64.Imported.caller_outside_delta _ valid p covered)
  rw [call.pushed]
  exact congrArg (fun value => some (none, value)) changed

end Crypto.BlsFp12MulLine.X86_64
