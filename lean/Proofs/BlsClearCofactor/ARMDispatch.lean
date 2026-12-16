import Proofs.BlsClearCofactor.ARMPairs
import Proofs.BlsClearCofactor.ARMRequest

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsClearCofactor.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsClearCofactorImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)

variable {base : Word} {k : Callee} {s t : State}

theorem paired (a : Request base k s) (b : Request base k t) (same : Public k s t) :
    ∃ l r e, e.length ≤ bound k ∧ Outcome base k s l e ∧ Outcome base k t r e := by
  cases k with
  | signed =>
    obtain ⟨x,rfl⟩ := a
    obtain ⟨y,rfl⟩ := b
    exact signed_pair x y same
  | psi =>
    obtain ⟨x,rfl⟩ := a
    obtain ⟨y,rfl⟩ := b
    exact psi_pair x y same
  | double =>
    obtain ⟨x,rfl,align⟩ := a
    obtain ⟨y,rfl,_⟩ := b
    exact double_pair x y align same
  | psi2 =>
    obtain ⟨x,rfl⟩ := a
    obtain ⟨y,rfl⟩ := b
    exact psi2_pair x y same
  | neg =>
    obtain ⟨x,rfl⟩ := a
    obtain ⟨y,rfl⟩ := b
    exact neg_pair x y same
  | add =>
    obtain ⟨x,rfl,align⟩ := a
    obtain ⟨y,rfl,_⟩ := b
    exact add_pair x y align same

def budget : Nat → Nat
  | 0 => 10
  | n+1 => if h : n < 12 then
      budget n + ((setup (op ⟨n,h⟩)).length + 1) + bound (op ⟨n,h⟩).callee
    else budget n

def stepsBound := budget 12 + 8

theorem budget_succ (n : Site) : budget (n.val+1) =
    budget n.val + ((setup (op n)).length + 1) + bound (op n).callee := by
  rw [budget,dif_pos n.isLt]

#print axioms paired
end Crypto.BlsClearCofactor.ARM64
