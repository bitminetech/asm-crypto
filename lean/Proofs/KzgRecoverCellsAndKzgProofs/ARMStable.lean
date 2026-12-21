import Proofs.KzgRecoverCellsAndKzgProofs.ARMEntryPath

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.BatchImages.ARM64
open Gate
open Range (low high)
variable {l : Layout} {v : Input} {s : State} {c : Context}

def held (s : State) := (bank s,s.readReg64 .x25)

private theorem preserved (s : State) :
    held (runDecoded low s) = held s ∧ held (runDecoded high s) = held s := by
  simp [held,bank,low,high,runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,
    State.readReg,State.writeReg,State.advancePC,State.setPC,State.setPState]
  all_goals split <;> split <;> repeat' constructor

theorem stable {base ptr} (h : Gate.Entry v base ptr s) : held (runChecks s) = held s := by
  have eq : held (first s) = held s := by
    rw [first,Lengths.effect s .receivedCells h.read]
    rfl
  dsimp only [runChecks,Range.run]
  split
  · split <;> simp only [(preserved _).2,(preserved _).1,eq]
  exact eq

attribute [local irreducible] pending

theorem Dispatch.args (h : Dispatch c l v s) :
    bank (screened s) = workArgs l s ∧
    ((screened s).readReg64 .x25).toNat = v.indices.length ∧
    (screened s).mem = Crypto.HMACSHA256.ARM64.frameMem s 96 ∧ (screened s).status = .Running := by
  obtain ⟨_,b,n,m⟩ := h.entry.checked h.enough
  have g := h.stage.entry
  unfold screened
  have eq := Prod.mk.inj (stable g)
  refine ⟨eq.1.trans b,?_,(result g).2.1.trans m,(result g).2.2.trans ?_⟩
  · exact (congrArg BitVec.toNat eq.2).trans n
  · unfold pending; exact h.advance

#print axioms stable
#print axioms Dispatch.args
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
