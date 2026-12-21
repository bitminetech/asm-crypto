import Proofs.KzgRecoverCellsAndKzgProofs.X86CellDone
import Proofs.KzgRecoverCellsAndKzgProofs.X86OrderGate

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


open Entrance.Ascending (Ordered)
open Crypto.Kzg.VerifyCellKzgProofBatch (ReadRows ValidationLog)

structure Access (c : Context) (l : Layout) (v : Input) (u s : Cpu) : Prop where
  init : Grants c .init s
  test : Grants c .test (first s)
  target : canonical (c.base + 234#64) = true
  sites : Supply c l v u (first s)

theorem Access.beginRows (a : Access c l v u s) (e : Entry l v u)
    (h : Ordered c l v u s) :
    Path c s (rangeEvents (code .init) s) (first s) ∧ Here c l v u [] (first s) := by
  have path : Path c s (rangeEvents (code .init) s) (first s) :=
    replay .init s h.pc h.image a.init
  obtain ⟨row,pos,_⟩ := (Held.start e h).beginRows h.pc
  exact ⟨path,row,pos,⟨ReadRows.empty _ _,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩,
    Blocks.keep path h.image,a.test,a.target⟩

structure Segment (c : Context) (l : Layout) (v : Input) (u s : Cpu)
    (xs : List Crypto.X86_64.Event) (j : Log) (res : Option (List CosetEvals)) (z : Cpu) : Prop where
  init : Path c s xs (first s)
  run : Run c l v u (first s) j res z

theorem Access.paired (a : Access c l v u s) (b : Access c l v w t)
    (e : Entry l v u) (f : Entry l v w)
    (h : Ordered c l v u s) (g : Ordered c l v w t)
    (sp : u.regs.get .rsp = w.regs.get .rsp) :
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
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
