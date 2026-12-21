import Proofs.KzgRecoverCellsAndKzgProofs.ARMCellDone
import Proofs.KzgRecoverCellsAndKzgProofs.ARMOrderGate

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


open Entrance.Ascending (Ordered)
open Crypto.Kzg.VerifyCellKzgProofBatch (ReadRows ValidationLog)

structure Access (c : Context) (l : Layout) (v : Input) (u s : State) : Prop where
  init : Grants c .init s
  test : Grants c .test (first s)
  sites : Supply c l v u (first s)

theorem Access.beginRows (a : Access c l v u s) (e : Entry l v u)
    (h : Ordered c l v u s) :
    Path c s (decodedEvents (code .init) s) (first s) ∧ Here c l v u [] (first s) := by
  have path : Path c s (decodedEvents (code .init) s) (first s) :=
    replay .init s h.pc h.image a.init
  obtain ⟨row,pos,_⟩ := (Held.start e h).beginRows h.pc
  exact ⟨path,row,pos,⟨ReadRows.empty _ _,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩,
    Blocks.keep path h.image,a.test⟩

structure Segment (c : Context) (l : Layout) (v : Input) (u s : State)
    (xs : List InstructionObservation) (j : Log) (res : Option (List CosetEvals)) (z : State) : Prop where
  init : Path c s xs (first s)
  run : Run c l v u (first s) j res z

theorem Access.paired (a : Access c l v u s) (b : Access c l v w t)
    (e : Entry l v u) (f : Entry l v w)
    (h : Ordered c l v u s) (g : Ordered c l v w t)
    (sp : u.sp = w.sp) :
    ∃ xs j res z q, xs.length = 1 ∧ ValidationLog.length j ≤ v.cells.size * allowance + 3 ∧
      Segment c l v u s xs j res z ∧ Segment c l v w t xs j res q := by
  obtain ⟨left,h1⟩ := a.beginRows e h
  obtain ⟨right,g1⟩ := b.beginRows f g
  have same : stack u = stack w := by simp only [stack,sp]
  have eq := initTrace (h.pc.trans g.pc.symm) ((Held.start e h).stackEq (Held.start f g) sp)
  rw [← eq] at right
  obtain ⟨j,res,z,q,len,p,r⟩ := a.sites.paired b.sites same h1 g1
  exact ⟨_,j,res,z,q,rfl,len,⟨left,p⟩,⟨right,r⟩⟩

#print axioms Access.beginRows
#print axioms Access.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows
