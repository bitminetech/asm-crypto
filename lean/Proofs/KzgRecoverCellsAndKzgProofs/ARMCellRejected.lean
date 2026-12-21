import Proofs.KzgRecoverCellsAndKzgProofs.ARMCellExit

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


open Blocks (Restored Stopped returned returnLog)
open Entrance.Ascending (Ordered)
open Crypto.BlsMillerLoop (Unchanged)

structure Rejected (l : Layout) (v : Input) (u s : State) : Prop where
  restore : Restored u s
  ref : reference v = (s.readReg64 .x0,none)
  cells : Unchanged u.mem s.mem l.output
  proofs : Unchanged u.mem s.mem l.out
  inputs : ∀ i, Unchanged u.mem s.mem (l.source i)

theorem early (h : Stopped u s v) (e : Entry l v u) : Rejected l v u s := by
  obtain ⟨a,b,_,d⟩ := h.unpublished e
  exact ⟨h.restore,h.1,a,b,d⟩

theorem Invalid.reject (h : Invalid c l v u s) (exit : Exit c u s) :
    Rejected l v u (returned s) := by
  obtain ⟨ready,rc,mem⟩ := exit.effect
  have frame := h.table.outside.unpublished h.table.room.space
  refine ⟨ready,by rw [rc,h.code,h.ref],?_,?_,?_⟩
  · rw [mem]; exact frame.1
  · rw [mem]; exact frame.2.1
  · rw [mem]; exact frame.2.2

structure Plan (c : Context) (l : Layout) (v : Input) (u : State) : Prop where
  check : Entrance.Ascending.Plan c l v u
  rows : ∀ s, Ordered c l v u s → Access c l v u s
  leave : ∀ {s t init j}, Ordered c l v u t → Segment c l v u t init j none s →
    Invalid c l v u s → ExitTrace.Readable s

theorem Plan.exit (p : Plan c l v u) (h : Invalid c l v u s) (slots : Slots u s)
    {init j} (start : Ordered c l v u t) (seg : Segment c l v u t init j none s) :
    Exit c u s := by
  exact ⟨h.pc,h.bindings.sp,slots,h.image,h.live,p.leave start seg h⟩

structure Validated (c : Context) (l : Layout) (v : Input) (u : State) (ys : List CosetEvals)
    (s : State) : Prop extends Completed c l v u ys s where
  slots : Slots u s

#print axioms early
#print axioms Invalid.reject
#print axioms Plan.exit
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows
