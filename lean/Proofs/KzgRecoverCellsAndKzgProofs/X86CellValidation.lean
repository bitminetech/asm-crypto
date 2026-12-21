import Proofs.KzgRecoverCellsAndKzgProofs.X86CellRejected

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


open Blocks (ScreenPath returnLog returned)
open Crypto.Kzg.VerifyCellKzgProofBatch (ValidationLog)

inductive History where
  | stopped (screen : List Crypto.X86_64.Event)
  | rows (screen init : List Crypto.X86_64.Event) (rows : Log) (exit : List Crypto.X86_64.Event)

def History.length : History → Nat
  | .stopped xs => xs.length
  | .rows xs init j exit => xs.length + init.length + ValidationLog.length j + exit.length

def budget (v : Input) := 14 * v.indices.length + v.cells.size * allowance + 103

inductive Validation (c : Context) (l : Layout) (v : Input) (u : Cpu) :
    History → Option (List CosetEvals) → Cpu → Prop where
  | early {xs s} (check : ScreenPath c v u xs s) (bad : Rejected l v u s) :
      Validation c l v u (.stopped xs) none s
  | invalid {xs init j exit s z q} (check : ScreenPath c v u xs s)
      (rows : Segment c l v u s init j none z) (restore : Path c z exit q)
      (bad : Rejected l v u q) : Validation c l v u (.rows xs init j exit) none q
  | passed {xs init j ys s z} (check : ScreenPath c v u xs s)
      (rows : Segment c l v u s init j (some ys) z) (ok : Validated c l v u ys z) :
      Validation c l v u (.rows xs init j []) (some ys) z

theorem Validation.rejected {trace} (h : Validation c l v u trace none s) :
    Rejected l v u s := by
  cases h with
  | early _ bad | invalid _ _ _ bad => exact bad

theorem Validation.valid {trace} (h : Validation c l v u trace (some ys) s) :
    Validated c l v u ys s := by
  cases h with
  | passed _ _ ok => exact ok

attribute [local irreducible] first returned returnLog allowance

theorem Plan.paired (a : Plan c l v u) (b : Plan c l v w)
    (sp : u.regs.get .rsp = w.regs.get .rsp) :
    ∃ log : History, ∃ res z q, log.length ≤ budget v ∧
      Validation c l v u log res z ∧ Validation c l v w log res q := by
  have e := a.check.screen.entry
  have f := b.check.screen.entry
  obtain ⟨s,t,xs,p,r,n,done⟩ := a.check.paired b.check sp
  rcases done with ⟨h,g⟩ | ⟨h,g⟩
  · exact ⟨.stopped xs,none,_,_,by simp only [History.length,budget]; omega,
      .early p (early h e),.early r (early g f)⟩
  obtain ⟨init,j,res,z,q,len,m,left,right⟩ :=
    (a.rows s h).paired (b.rows t g) e f h g sp
  have slots := left.slots e h
  have other := right.slots f g
  cases res with
  | some ys =>
    exact ⟨.rows xs init j [],some ys,z,q,by simp only [History.length,budget,List.length_nil]; omega,
      .passed p left ⟨success left.run,slots⟩,.passed r right ⟨success right.run,other⟩⟩
  | none =>
    have bad := failure left.run
    have bad' := failure right.run
    have one := a.exit bad slots
    have two := b.exit bad' other
    have path := two.path
    rw [← one.trace two sp] at path
    exact ⟨.rows xs init j (returnLog z),none,_,_,
      by simp only [History.length,budget,Blocks.returnCost]; omega,
      .invalid p left one.path (bad.reject one),.invalid r right path (bad'.reject two)⟩

#print axioms Validation.rejected
#print axioms Validation.valid
#print axioms Plan.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
