import Proofs.BlsFp12Square.ARMBoundary
import Proofs.BlsFp12Square.ARMReadability

namespace Crypto.BlsFp12Square.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (local_permissions local_codeLoaded)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Kzg.FrMul (pack)
open Crypto.ChaCha20.ARM64 (execute)

theorem LinkedExecution.permissions {base : Word} {s t : Arm64.State} {events}
    (path : LinkedExecution base s events t) (p : Word) : t.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | step allowed _ _ _ _ ih =>
    apply ih.trans
    cases allowed with
    | localStep localOp => exact local_permissions _ localOp _ p
    | call => rfl

theorem LinkedExecution.loaded {base : Word} {s t : Arm64.State} {events}
    (path : LinkedExecution base s events t) (old : Loaded base s) : Loaded base t := by
  induction path with
  | nil => exact old
  | step allowed _ _ _ _ ih =>
    apply ih
    refine ⟨fun image => ?_⟩
    cases allowed with
    | localStep localOp => exact local_codeLoaded _ localOp _ (old.images image)
    | call d => rw [Crypto.Poly1305.ARM64.call_state]; exact old.images image

theorem Context.advance {base : Word} (c : Invocation base) {s t : Arm64.State} {events}
    (ctx : Context base c.cpu s) (path : LinkedExecution base s events t)
    (unchanged : ∀ p, (constants base).Contains p ∨ (squared base).Contains p → t.mem.cells p = s.mem.cells p) :
    Context base c.cpu t := by
  have short : (Crypto.BlsFp2Mul.ARM64.wordRegion (constants base).base 6).Valid := by
    have h := c.constantsValid
    change (constants base).base.toNat + 56 ≤ 2^64 at h
    change (constants base).base.toNat + 48 ≤ 2^64
    omega
  refine ⟨fun p => (path.permissions p).trans (ctx.perms p),
    fun p n h => path.readable p n (ctx.readable p n h), ?_, ?_, ?_⟩
  · rw [← ctx.modulus]
    apply congrArg pack
    apply Crypto.BlsFp2Mul.ARM64.readWords_of_cells _ _ short
    intro p inShort
    apply unchanged p ∘ Or.inl
    change (constants base).base.toNat ≤ p.toNat ∧ p.toNat < (constants base).base.toNat + 48 at inShort
    change (constants base).base.toNat ≤ p.toNat ∧ p.toNat < (constants base).base.toNat + 56
    exact ⟨inShort.1, by have := inShort.2; omega⟩
  · rw [← ctx.inverse]
    apply read64_eq_of_cells _
    intro i
    apply unchanged _ ∘ Or.inl
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.constantsValid _ (by change 48 + i.val < 56; have := i.isLt; omega)
  · rw [← ctx.square]
    apply congrArg pack
    exact Crypto.BlsFp2Mul.ARM64.readWords_of_cells _ _ c.squaredValid (fun p held => unchanged p (.inr held))

theorem Context.after_call {base : Word} (c : Invocation base) {s t : Arm64.State} {events} {site : Site}
    (ctx : Context base c.cpu s) (path : LinkedExecution base s events t)
    (step : Step (layout c.cpu) site s.mem t.mem) : Context base c.cpu t := by
  apply ctx.advance c path
  intro p held
  refine step.frame p ?_ ?_
  · intro touches
    rcases held with pool | square
    · exact c.stackConstants p ⟨child_inside c p touches, pool⟩
    · exact c.stackSquared p ⟨child_inside c p touches, square⟩
  · intro touches
    rcases held with pool | square
    · exact result_constants c site.destination p ⟨touches, pool⟩
    · exact result_squared c site.destination p ⟨touches, square⟩

end Crypto.BlsFp12Square.ARM64
