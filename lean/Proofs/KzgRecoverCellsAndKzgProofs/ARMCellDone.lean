import Proofs.KzgRecoverCellsAndKzgProofs.ARMCellLoop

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


structure Completed (c : Context) (l : Layout) (v : Input) (u : State)
    (ys : List CosetEvals) (s : State) : Prop where
  state : Row l v u ys.length s
  data : Checked l v ys s.mem
  count : ys.length = v.cells.size
  parsed : v.cells.mapM cellToCosetEvals = .ok ys.toArray
  pc : s.pc = c.base + 220#64
  image : Installed c s

structure Invalid (c : Context) (l : Layout) (v : Input) (u s : State) : Prop extends Held l v u s where
  ref : reference v = (10,none)
  code : s.readReg64 .x0 = 10
  pc : s.pc = c.base + 1076#64
  image : Installed c s

variable {start : State} {j : Log} {r : Trace}

theorem success (h : Run c l v u start j (some ys) s) : Completed c l v u ys s := by
  cases h with
  | @complete rs ys s log z prev done exit =>
    obtain ⟨path,rfl⟩ := exit
    have here : Here c l v u ys s := prev.here
    have ge := Nat.not_lt.mpr done.ge
    have pos := here.guard.2.2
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
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows
