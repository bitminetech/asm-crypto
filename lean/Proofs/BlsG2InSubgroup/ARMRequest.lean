import Proofs.BlsG2InSubgroup.ARMPsiResources
import Proofs.BlsG2InSubgroup.ARMNegResources
import Proofs.BlsG2InSubgroup.ARMArithmeticResources
import Proofs.BlsG2InSubgroup.ARMSignedResources

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2InSubgroup.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsG2InSubgroupImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG2Double (pointRegion readPoint decode)
open Crypto.BlsG2Mul (Holds Canonical)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def Request (base : Word) : Callee → State → Prop
  | .signed, s => ∃ c : BlsG2MulNegX.ARM64.Resources (target base .signed), c.cpu = s
  | .psi, s => ∃ c : BlsPsi.ARM64.Invocation (target base .psi), c.cpu = s
  | .double, s => ∃ c : BlsG2Double.ARM64.Resources (target base .double), c.cpu = s ∧ (target base .double).toNat % 4 = 0
  | .psi2, s => ∃ c : BlsPsi2.ARM64.Invocation (target base .psi2), c.cpu = s
  | .neg, s => ∃ c : BlsG2Neg.ARM64.AmbientInvocation (target base .neg), c.cpu = s
  | .add, s => ∃ c : BlsG2Add.ARM64.Resources (target base .add), c.cpu = s ∧ (target base .add).toNat % 4 = 0

variable {base : Word} {c : Invocation base} {s : State} {n : Site}

theorem request (h : Nested c s (op n).callee) (a : Args (loc c.cpu) s (op n))
    (tr : Tracks (loc c.cpu) (inputPoint c.cpu) n.val s.mem) :
    Request base (op n).callee s := by
  have x := tr.src (n := n)
  have legal := (checked n).1
  cases eq : op n with
  | signed i j k =>
    rw [eq] at a h x legal
    simp only [Op.legal,Bool.and_eq_true,bne_iff_ne] at legal
    obtain ⟨⟨⟨⟨ab,ad⟩,bd⟩,bp⟩,dp⟩ := legal
    have slots : i ≠ .result ∧ j ≠ .result ∧ k ≠ .result := by
      rcases n with ⟨_ | _ | _ | n,lt⟩
      · simp [op,plan] at eq
        rcases eq with ⟨rfl,rfl,rfl⟩
        decide
      · simp [op,plan] at eq
      · simp [op,plan] at eq
      · omega
    exact ⟨signedResources h a.1 a.2.1 a.2.2 ab ad bd bp dp slots.1 slots.2.1 slots.2.2 x,rfl⟩
  | add i j k =>
    rw [eq] at a h x legal
    simp only [Op.legal,Bool.and_eq_true,bne_iff_ne] at legal
    exact ⟨addResources h a.1 a.2.1 a.2.2 legal.1.1 legal.1.2 legal.2 x (tr.right eq),rfl,h.pc_aligned⟩
  | psi2 i =>
    rw [eq] at a h x legal
    simp only [Op.legal,bne_iff_ne] at legal
    exact ⟨psi2Resources h a legal x,rfl⟩
  | psi i j =>
    rw [eq] at a h x legal
    simp only [Op.legal,Bool.and_eq_true,bne_iff_ne] at legal
    exact ⟨psiResources h a.1 a.2 legal.1 legal.2 x,rfl⟩
  | double i j =>
    rw [eq] at a h x legal
    simp only [Op.legal,Bool.and_eq_true,bne_iff_ne] at legal
    exact ⟨doubleResources h a.1 a.2 legal.1 legal.2 x,rfl,h.pc_aligned⟩
  | neg i j =>
    rw [eq] at a h x legal
    simp only [Op.legal,Bool.and_eq_true,bne_iff_ne] at legal
    exact ⟨negResources h a.1 a.2 legal.1 legal.2 x,rfl⟩

#print axioms request
end Crypto.BlsG2InSubgroup.ARM64
