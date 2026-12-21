import Proofs.KzgRecoverCellsAndKzgProofs.ARMCellReturn
import Proofs.KzgVerifyCellKzgProofBatch.ValidationLoop

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)

open EthLib.Cryptography.Kzg (CosetEvals cellToCosetEvals)
open CellRow (Checked make)
open Parse (child target Start)
open Crypto.Kzg.BlobToPoly.ARM64 (CellVerifierSite SerialResult)

variable {c : Context} {l : Layout} {v : Input} {u w s t z q : State}
  {ys : List CosetEvals} {y : CosetEvals} {xs args body : List InstructionObservation}


open Crypto.Kzg.VerifyCellKzgProofBatch (RowTrace ValidationLoop ValidationLog)

abbrev Trace := RowTrace InstructionObservation InstructionObservation

inductive Step (c : Context) (l : Layout) (v : Input) (u : State) (ys : List CosetEvals) (s : State) :
    Trace → Option CosetEvals → State → Prop where
  | more {xs args body tail z y}
      (visit : Visit c l v u ys s xs args body z)
      (run : Path c z tail (following z))
      (next : Here c l v u (ys ++ [y]) (following z)) :
      Step c l v u ys s ⟨xs,args,body,tail⟩ (some y) (following z)
  | bad {xs args body tail z}
      (visit : Visit c l v u ys s xs args body z)
      (run : Path c z tail (gated z))
      (status : z.readReg64 .x0 = 10) (err : reference v = (10,none))
      (image : Installed c (gated z)) :
      Step c l v u ys s ⟨xs,args,body,tail⟩ none (gated z)

def traversal (c : Context) (l : Layout) (v : Input) (u : State) :
    ValidationLoop State InstructionObservation InstructionObservation CosetEvals where
  here := Here c l v u
  step := Step c l v u
  exitPath s log t := Path c s log t ∧ t = tested s

theorem Step.next {r : Trace} (h : Step c l v u ys s r (some y) z) :
    Here c l v u (ys ++ [y]) z := by
  cases h with
  | more _ _ next => exact next

theorem Visit.cost (h : Visit c l v u ys s xs args body z) (tail : List InstructionObservation)
    (len : tail.length ≤ 4) : (RowTrace.mk xs args body tail).length ≤ allowance := by
  have count : args.length = 4 := h.count
  have bound := h.bound
  simp only [RowTrace.length,allowance,h.length,count]
  omega

attribute [local irreducible] gated following tested

theorem Visit.step (h : Visit c l v u ys s xs args body z) (g : Visit c l v w ys t xs args body q)
    (same : stack u = stack w) (a : Post c z) (b : Post c q) :
    ∃ r signal next last, RowTrace.length r ≤ allowance ∧
      Step c l v u ys s r signal next ∧ Step c l v w ys t r signal last := by
  obtain ⟨first,second⟩ := h.equalLog g same
  have n : (gateEvents z).length = 1 := rfl
  have eq := h.answer.2.status.trans g.answer.2.status.symm
  rcases h.outcome with ⟨y,zero,read,left⟩ | ⟨bad,err⟩
  · rcases g.outcome with ⟨y',zero',other,right⟩ | ⟨bad,_⟩
    · have yes : y = y' := Except.ok.inj (read.symm.trans other)
      subst y'
      obtain ⟨l,done⟩ := h.advance a zero left
      obtain ⟨r,endRow⟩ := g.advance b zero' right
      rw [← first,← second] at r
      have m : (backEvents z).length = 2 := rfl
      exact ⟨_,some y,_,_,h.cost _ (by rw [List.length_append,n,m]; decide),
        .more h l done,.more g r endRow⟩
    · exact False.elim ((by decide : (0 : BitVec 64) ≠ 10) (zero.symm.trans (eq.trans bad)))
  · have l := h.path a
    have r := g.path b
    rw [← first] at r
    exact ⟨_,none,_,_,h.cost _ (by omega),.bad h l bad err (Blocks.keep l a.image),
      .bad g r (eq.symm.trans bad) err (Blocks.keep r b.image)⟩

#print axioms Step.next
#print axioms Visit.cost
#print axioms Visit.step
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows
