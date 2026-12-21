import Proofs.KzgRecoverCellsAndKzgProofs.ARMOuterEnter

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : State} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}


attribute [local irreducible] polynomial

structure Back (c : Context) (s : State) : Prop extends Access c .advance s where
  pc : s.pc = c.base + 644#64

theorem Back.next (a : Back c s) (h : At l v u ys i s)
    (_hi : i < (absent v).size) (d : Holds l v (polynomial v (i+1)) s.mem) :
    Head l v u ys (i+1) (run .advance s) ∧
    (run .advance s).pc = c.base + 456#64 := by
  have inc : index s + 1 = BitVec.ofNat 64 (i+1) := by rw [h.iter,BitVec.ofNat_add];rfl
  have regs : main (run .advance s) = main s := by
    rw [Control.advance]
    simp (config := {decide := true}) [main,bank,State.setPC,State.writeReg64,State.readReg64,
      RegFile.read,RegFile.write]
  have core : StateAt l v u ys (run .advance s) := by
    apply h.toStateAt.change (a := .short) regs (by rw [Control.advance];exact h.live) _ (.inl rfl)
    rw [Control.advance]
    exact ⟨fun _ _ _ _ => rfl⟩
  refine ⟨⟨⟨core,?_,?_,?_⟩,?_⟩,?_⟩ <;> rw [Control.advance]
  · exact h.length
  · exact inc
  · exact h.short
  · exact d
  · change s.pc + (-188#64) = _
    rw [a.pc,BitVec.add_assoc];rfl

#print axioms Back.next
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
