import Proofs.BlsFp6Mul.X86Dispatch

namespace Crypto.BlsFp6Mul.X86_64

open X86 Crypto.Baseline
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

theorem Context.after_step {base : Val} (c : Invocation base) {s t : Cpu} {site : Site}
    (h : Context c.cpu s) (step : Step (layout c.cpu) site (byteView s.mem) (byteView t.mem)) :
    Context c.cpu t := by
  apply Context.of_cells c h
  intro p inPool
  exact step.cells p (fun x => c.stackPool p ⟨child_inside c p x, inPool⟩)
    (fun y => c.stackPool p ⟨work_inside c p (operand_inside (valid_layout c) (.scratch site.output) p y), inPool⟩)

theorem Placed.after_step {base : Val} (c : Invocation base) {s t : Cpu} {site : Site}
    (h : Placed c.cpu s c.authority) (step : Step (layout c.cpu) site (byteView s.mem) (byteView t.mem)) :
    Placed c.cpu t c.authority := by
  apply h.of_cells c.codeValid
  intro i p held
  exact step.cells p (fun x => c.stackCode i p ⟨child_inside c p x, held⟩)
    (fun y => c.stackCode i p ⟨work_inside c p (operand_inside (valid_layout c) (.scratch site.output) p y), held⟩)

theorem call_outside {base : Val} (c : Invocation base) {s args child : Cpu} {site : Site} {off : Nat}
    {events : List Event} (call : Dispatched c.cpu s args child site off c.authority events)
    (p : Val) (away : ¬(layout c.cpu).child.Contains p) :
    (byteView child.mem).cells p = (byteView s.mem).cells p := by
  have location : (⟨child.regs.get .rsp, 8⟩ : Region) = BlsFp12Conjugate.slice (stack c.cpu) 312 8 := by
    rw [call.entry.stack]
    change (⟨c.cpu.regs.get .rsp - 824#64 - 8#64, 8⟩ : Region) = ⟨c.cpu.regs.get .rsp - 1144#64 + 312#64, 8⟩
    congr 1
    bv_omega
  have valid : (⟨child.regs.get .rsp, 8⟩ : Region).Valid := by
    rw [location]
    exact BlsFp12Conjugate.slice_valid _ _ _ c.stackValid (by change 312+8 ≤ 1144; decide) (by decide)
  have covered : ¬(⟨child.regs.get .rsp, 8⟩ : Region).Contains p := by
    rw [location, child_slice] at *
    have eq : BlsFp12Conjugate.slice (stack c.cpu) 312 8 =
      BlsFp12Conjugate.slice (BlsFp12Conjugate.slice (stack c.cpu) 0 320) 312 8 := by simp [BlsFp12Conjugate.slice]
    rw [eq]
    intro hits
    exact away (BlsFp12Conjugate.slice_inside _ _ _
      (BlsFp12Conjugate.slice_valid _ 0 320 c.stackValid (by change 320 ≤ 1144; decide) (by decide))
      (by change 312+8 ≤ 320; decide) (by decide) _ hits)
  have changed := Crypto.HMACSHA256.X86_64.store64_outside s.mem (child.regs.get .rsp)
    (resume off c.cpu.rip) p (Crypto.ARM64.Imported.caller_outside_delta _ valid p covered)
  rw [call.pushed]
  exact congrArg (fun value => some (none, value)) changed

end Crypto.BlsFp6Mul.X86_64
