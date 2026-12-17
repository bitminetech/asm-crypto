import Proofs.BlsG2Uncompress.RISCVAddLink
import Proofs.BlsFp2Sqrt.RISCV64Equal

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.Baseline (BorrowScope)
open Crypto.BlsFp6Mul.RISCV64 (view restore_replay)
open Crypto.BlsFpSqrt.RISCV64.Standard (restore_poly restore_power)
open Crypto.BlsFpInverse.RISCV64.Standard (EnclosingFull linkStep powerEntry link_effect)
open Crypto.BlsFp2Sqrt.RISCV64 (Native FullPath)

theorem restore_inverse {sc : BorrowScope} {c : Crypto.BlsFpInverse.RISCV64.Standard.Invocation base}
    (path : Crypto.BlsFpInverse.RISCV64.Standard.Native c events t) (eq : c.cpu = view sc s) :
    ∃ out, EnclosingFull (base := base) s events out ∧ t = view sc out ∧
      ∀ p, ¬sc.exclusive p → out.mem.cells p = s.mem.cells p := by
  cases path with
  | @call mid front middle back prologue power _ tail =>
    obtain ⟨before, introPath, beforeView, introFrame⟩ := restore_poly prologue s eq
    have aligned : c.cpu.pc.toNat % 2 = 0 := c.pc.symm ▸ c.codeAligned
    have link : powerEntry c.cpu = view sc (linkStep before) := by
      rw [← link_effect c.cpu aligned, beforeView]
      rfl
    obtain ⟨after, powPath, afterView, powFrame⟩ := restore_power power (linkStep before) link
    obtain ⟨out, tailPath, seen, frame⟩ := restore_poly tail after afterView
    rw [show c.cpu.pc = s.pc by rw [eq]; rfl] at introPath
    rw [show mid.pc = after.pc by rw [afterView]; rfl] at tailPath
    exact ⟨out, ⟨front, middle, back, before, after, rfl, introPath, powPath, tailPath⟩, seen,
      fun p h => (frame p h).trans ((powFrame p h).trans (introFrame p h))⟩

theorem restore_root {sc : BorrowScope} {c : Crypto.BlsFp2Sqrt.RISCV64.Invocation base}
    (path : Native c a events t) (eq : a = view sc s) :
    ∃ out, FullPath base s events out ∧ t = view sc out ∧
      ∀ p, ¬sc.exclusive p → out.mem.cells p = s.mem.cells p := by
  induction path generalizing s with
  | empty => exact ⟨s, .empty _, eq, fun _ _ => rfl⟩
  | segment _ _ _ step =>
    obtain ⟨out, replay, seen, frame⟩ := restore_replay step s eq
    exact ⟨out, .segment replay, seen, frame⟩
  | power _ step =>
    obtain ⟨out, replay, seen, frame⟩ := restore_power step s eq
    exact ⟨out, .power replay, seen, frame⟩
  | inverse _ _ _ step =>
    obtain ⟨out, replay, seen, frame⟩ := restore_inverse step eq
    exact ⟨out, .inverse replay, seen, frame⟩
  | append _ _ first last =>
    obtain ⟨mid, before, initial, prior⟩ := first eq
    obtain ⟨out, after, seen, frame⟩ := last initial
    exact ⟨out, .append before after, seen, fun p h => (frame p h).trans (prior p h)⟩

#print axioms restore_inverse
#print axioms restore_root

end Crypto.BlsG2Uncompress.RISCV64
