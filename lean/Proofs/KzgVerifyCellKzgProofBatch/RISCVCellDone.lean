import Proofs.KzgVerifyCellKzgProofBatch.RISCVCellLoop

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Cells
open Entrance.Blocks (Context Installed Path)
open Entrance.Rows
open Entrance (stack)
open Crypto.RISCV64 (CPU)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals cellToCosetEvals)
open CellRow (Checked)
open Parse (child target Start)
open Crypto.Kzg.BlobToPoly.RISCV64 (CellVerifierSite SerialResult)
open Crypto.RISCV64 (Access)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : CPU} {p : Prefix}
  {ys : List CosetEvals} {y : CosetEvals}

structure Completed (c : Context) (l : Layout) (v : Input) (t : CPU) (p : Prefix)
    (ys : List CosetEvals) (s : CPU) : Prop where
  state : RowState l v t p ys.length s
  data : Checked l v p ys s.mem
  count : ys.length = v.commitments.size
  parsed : v.cells.mapM cellToCosetEvals = .ok ys.toArray
  pc : s.pc = c.base + BitVec.ofNat 64 (site .cells).stop
  image : Installed c s

structure Invalid (c : Context) (v : Input) (t s : CPU) : Prop where
  ref : reference v = (10,none)
  code : s.reg 10 = 10
  pc : s.pc = c.base + BitVec.ofNat 64 (Entrance.Blocks.offset .restore)
  sp : s.reg 2 = (stack t).body
  image : Installed c s

variable {first : CPU} {j : Log} {r : Trace}

theorem success (h : Run c l v t p first j (some ys) s) :
    Completed c l v t p ys s ∧ Entrance.Arrays.Keep first s := by
  cases h with
  | @complete rs ys s log u prev done exit =>
    obtain ⟨path,rfl⟩ := exit
    have here : Here c l v t p ys s := prev.here
    obtain ⟨count,parsed,pc⟩ := here.done (Nat.not_lt.mpr done.ge)
    have after := here.cursor.frame.1
    exact ⟨⟨here.test.1,here.test.2,count,parsed,pc,
      Entrance.Blocks.keep path here.cursor.image⟩,(keep prev).trans after⟩

theorem Step.error (h : Step c l v t p ys s r none u) : Invalid c v t u := by
  cases h with
  | @bad _ _ _ _ z visit fail run err =>
    obtain ⟨stable,mem,status⟩ := gate_frame .cells z
    exact ⟨err,status.1.trans fail.result,fail.position,stable.1.trans visit.state.bind.sp,
      Entrance.Blocks.sameImage fail.image mem⟩

theorem failure (h : Run c l v t p first j none s) : Invalid c v t s := by
  cases h with
  | error _ last => exact Step.error last

theorem Completed.restart (h : Completed c l v t p ys s) :
    Counter.At c (.restart true) s :=
  ⟨h.pc,h.image⟩

#print axioms success
#print axioms failure
#print axioms Completed.restart
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Cells
