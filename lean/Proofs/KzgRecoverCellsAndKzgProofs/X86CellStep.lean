import Proofs.KzgRecoverCellsAndKzgProofs.X86CellReturn
import Proofs.KzgVerifyCellKzgProofBatch.ValidationLoop

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path)

open EthLib.Cryptography.Kzg (CosetEvals cellToCosetEvals)
open CellRow (Checked make)
open Parse (child target Start)
open Crypto.Kzg.BlobToPoly.X86_64 (CellVerifierSite SerialResult)
open Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Parse (ParserGrant)
open Crypto.X86_64 (byteView)

variable {c : Context} {l : Layout} {v : Input} {u w s t z q : Cpu}
  {ys : List CosetEvals} {y : CosetEvals} {xs args body : List Crypto.X86_64.Event}


open Crypto.Kzg.VerifyCellKzgProofBatch (RowTrace ValidationLoop ValidationLog)

abbrev Trace := RowTrace Crypto.X86_64.Event Crypto.X86_64.Event

inductive Step (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals) (s : Cpu) :
    Trace → Option CosetEvals → Cpu → Prop where
  | more {xs args body tail z y}
      (visit : Visit c l v u ys s xs args body z)
      (run : Path c z tail (following z))
      (zero : z.regs.get .rax = 0) (restart : canonical (c.base + 182#64) = true)
      (next : Here c l v u (ys ++ [y]) (following z)) :
      Step c l v u ys s ⟨xs,args,body,tail⟩ (some y) (following z)
  | bad {xs args body tail z}
      (visit : Visit c l v u ys s xs args body z)
      (run : Path c z tail (gated z))
      (status : z.regs.get .rax = 10) (err : reference v = (10,none))
      (image : Installed c (gated z)) :
      Step c l v u ys s ⟨xs,args,body,tail⟩ none (gated z)

def traversal (c : Context) (l : Layout) (v : Input) (u : Cpu) :
    ValidationLoop Cpu Crypto.X86_64.Event Crypto.X86_64.Event CosetEvals where
  here := Here c l v u
  step := Step c l v u
  exitPath s log t := Path c s log t ∧ t = tested s

theorem Step.next {r : Trace} (h : Step c l v u ys s r (some y) z) :
    Here c l v u (ys ++ [y]) z := by
  cases h with
  | more _ _ _ _ next => exact next

theorem Visit.cost (h : Visit c l v u ys s xs args body z) (tail : List Crypto.X86_64.Event)
    (len : tail.length ≤ 4) : (RowTrace.mk xs args body tail).length ≤ allowance := by
  have count : args.length = 5 := h.count
  have bound := h.bound
  simp only [RowTrace.length,allowance,h.length,count]
  omega

attribute [local irreducible] gated following tested

theorem Visit.step (h : Visit c l v u ys s xs args body z) (g : Visit c l v w ys t xs args body q)
    (same : stack u = stack w) (a : Post c z) (b : Post c q) :
    ∃ r signal next last, RowTrace.length r ≤ allowance ∧
      Step c l v u ys s r signal next ∧ Step c l v w ys t r signal last := by
  obtain ⟨first,second⟩ := h.equalLog g same
  have n : (gateEvents z).length = 2 := rfl
  have eq := h.answer.2.status.trans g.answer.2.status.symm
  rcases h.outcome with ⟨y,zero,read,left⟩ | ⟨bad,err⟩
  · rcases g.outcome with ⟨y',zero',other,right⟩ | ⟨bad,_⟩
    · have yes : y = y' := Except.ok.inj (read.symm.trans other)
      subst y'
      obtain ⟨l,done⟩ := h.advance a zero left
      obtain ⟨r,endRow⟩ := g.advance b zero' right
      rw [← first,← second] at r
      have m : (backEvents z).length = 2 := rfl
      exact ⟨_,some y,_,_,h.cost _ (by rw [List.length_append,n,m]),
        .more h l zero a.restart done,.more g r zero' b.restart endRow⟩
    · exact False.elim ((by decide : (0 : BitVec 64) ≠ 10) (zero.symm.trans (eq.trans bad)))
  · have l := h.path a
    have r := g.path b
    rw [← first] at r
    exact ⟨_,none,_,_,h.cost _ (by omega),.bad h l bad err (Blocks.keep l a.image),
      .bad g r (eq.symm.trans bad) err (Blocks.keep r b.image)⟩

#print axioms Step.next
#print axioms Visit.cost
#print axioms Visit.step
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
