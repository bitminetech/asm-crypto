import Proofs.BlsFp12CyclotomicSquare.ARMBoundary

namespace Crypto.BlsFp12CyclotomicSquare.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (local_permissions local_codeLoaded)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Kzg.FrMul (pack)
open Crypto.ChaCha20.ARM64 (execute)

theorem path_readable {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (path : LinkedExecution base s events t) (p : Word) (n : Nat) (read : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  induction path with
  | nil => exact read
  | step allowed _ _ _ _ ih =>
    apply ih
    cases allowed with
    | localStep ok => exact BlsFp12Mul.ARM64.local_readable _ ok _ p n read
    | call => exact read
    | pure effect => simpa only [effect.keepsMemory] using read

theorem Loaded.advance {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (placed : Loaded base s) (path : LinkedExecution base s events t) : Loaded base t :=
  ⟨fun image => path.keeps_code (placed.images image)⟩

theorem Context.advance {base : Word} (c : Invocation base) {s t : Arm64.State} {events}
    (ctx : Context base c.cpu s) (path : LinkedExecution base s events t)
    (unchanged : ∀ p, (constants base).Contains p ∨ (squared base).Contains p → t.mem.cells p = s.mem.cells p) :
    Context base c.cpu t := by
  have short : (Crypto.BlsFp2Mul.ARM64.wordRegion (constants base).base 6).Valid := by
    have h := c.constantsValid
    change (constants base).base.toNat + 56 ≤ 2^64 at h
    change (constants base).base.toNat + 48 ≤ 2^64
    omega
  refine ⟨fun p => (path.keeps_permissions p).trans (ctx.perms p),
    fun p n h => path_readable path p n (ctx.readable p n h), ?_, ?_, ?_⟩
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
    rw [← Destination.fp2Region_address] at touches
    rcases held with pool | square
    · exact output_constants c site.destination p ⟨touches, pool⟩
    · exact output_squared c site.destination p ⟨touches, square⟩

end Crypto.BlsFp12CyclotomicSquare.ARM64
