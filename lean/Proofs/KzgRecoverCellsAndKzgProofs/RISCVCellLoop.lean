import Proofs.KzgRecoverCellsAndKzgProofs.RISCVCellStep

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path)

open EthLib.Cryptography.Kzg (CosetEvals cellToCosetEvals)
open CellRow (Checked make)
open Parse (child target Start)
open Crypto.Kzg.BlobToPoly.RISCV64 (CellVerifierSite SerialResult)

variable {c : Context} {l : Layout} {v : Input} {u w s t z q : CPU}
  {ys : List CosetEvals} {y : CosetEvals} {xs args body : List (List Crypto.RISCV64.Access)}


open Crypto.Kzg.VerifyCellKzgProofBatch (ValidationLoop ValidationLog)

abbrev Log := ValidationLog (List Crypto.RISCV64.Access) (List Crypto.RISCV64.Access)
abbrev Reach (c : Context) (l : Layout) (v : Input) (u : CPU) :=
  (traversal c l v u).Reach
abbrev Run (c : Context) (l : Layout) (v : Input) (u : CPU) :=
  (traversal c l v u).Run v.cells.size

structure Supply (c : Context) (l : Layout) (v : Input) (u start : CPU) : Prop where
  entry : ∀ {rs ys s}, Reach c l v u start rs ys s → ys.length < v.cells.size →
    Invoke c l v u ys s
  returnSite : ∀ {rs ys s xs args body z}, Reach c l v u start rs ys s →
    Visit c l v u ys s xs args body z → Post c z

variable {start other : CPU}

theorem Supply.rule (a : Supply c l v u start) (b : Supply c l v w other)
    (same : stack u = stack w) :
    ValidationLoop.Pair (traversal c l v u) (traversal c l v w) start other
      v.cells.size allowance := by
  constructor
  · intro rs ys s t h g lt
    obtain ⟨xs,args,body,z,q,left,right⟩ := (a.entry h lt).paired (b.entry g lt) same
    obtain ⟨r,signal,out,last,len,p,n⟩ := left.step right (a.returnSite h left) (b.returnSite g right)
    refine ⟨r,signal,out,last,len,p,n,?_⟩
    intro y eq
    subst signal
    exact ⟨p.next,n.next⟩
  · intro rs ys s t h g ge
    have left : Here c l v u ys s := h.here
    have right : Here c l v w ys t := g.here
    obtain ⟨log,p,r,len⟩ := left.paired right
    exact ⟨log,_,_,by omega,(left.data.finished ge).1,⟨p,rfl⟩,⟨r,rfl⟩⟩

theorem Supply.paired (a : Supply c l v u start) (b : Supply c l v w other)
    (same : stack u = stack w)
    (h : Here c l v u [] start) (g : Here c l v w [] other) :
    ∃ log signal out last, ValidationLog.length log ≤ v.cells.size * allowance + 3 ∧
      Run c l v u start log signal out ∧ Run c l v w other log signal last :=
  (a.rule b same).paired h g

#print axioms Supply.rule
#print axioms Supply.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows
