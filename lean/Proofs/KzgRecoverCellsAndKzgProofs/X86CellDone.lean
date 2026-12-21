import Proofs.KzgRecoverCellsAndKzgProofs.X86CellLoop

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


structure Completed (c : Context) (l : Layout) (v : Input) (u : Cpu)
    (ys : List CosetEvals) (s : Cpu) : Prop where
  state : Row l v u ys.length s
  data : Checked l v ys (byteView s.mem)
  count : ys.length = v.cells.size
  parsed : v.cells.mapM cellToCosetEvals = .ok ys.toArray
  pc : s.rip = c.base + 234#64
  image : Installed c s

structure Invalid (c : Context) (l : Layout) (v : Input) (u s : Cpu) : Prop extends Held l v u s where
  ref : reference v = (10,none)
  code : s.regs.get .rax = 10
  pc : s.rip = c.base + 1339#64
  image : Installed c s

variable {start : Cpu} {j : Log} {r : Trace}

theorem success (h : Run c l v u start j (some ys) s) : Completed c l v u ys s := by
  cases h with
  | @complete rs ys s log z prev done exit =>
    obtain ⟨path,rfl⟩ := exit
    have here : Here c l v u ys s := prev.here
    have ge := Nat.not_lt.mpr done.ge
    have pos := here.guard.2.2.2
    rw [if_neg ge] at pos
    exact ⟨here.guard.1,here.guard.2.1,done,(here.data.finished ge).2,pos,Blocks.keep path here.image⟩

theorem Step.error (h : Step c l v u ys s r none z) : Invalid c l v u z := by
  cases h with
  | @bad _ _ _ _ z visit run status err image =>
    have pos := gatedPC visit.answer.1
    rw [status,if_neg (by decide)] at pos
    exact ⟨visit.row.gate.1.toHeld,err,(gatedStatus z).trans status,pos,image⟩

theorem failure (h : Run c l v u start j none s) : Invalid c l v u s := by
  cases h with
  | error _ last => exact Step.error last

#print axioms success
#print axioms Step.error
#print axioms failure
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
