import Proofs.KzgRecoverCellsAndKzgProofs.X86CellExit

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


open Blocks (Restored Stopped returned returnLog)
open Entrance.Ascending (Ordered)
open Crypto.BlsMillerLoop (Unchanged)

structure Rejected (l : Layout) (v : Input) (u s : Cpu) : Prop where
  restore : Restored u s
  ref : reference v = (s.regs.get .rax,none)
  cells : Unchanged (byteView u.mem) (byteView s.mem) l.output
  proofs : Unchanged (byteView u.mem) (byteView s.mem) l.out
  inputs : ∀ i, Unchanged (byteView u.mem) (byteView s.mem) (l.source i)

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

structure Plan (c : Context) (l : Layout) (v : Input) (u : Cpu) : Prop where
  check : Entrance.Ascending.Plan c l v u
  rows : ∀ s, Ordered c l v u s → Access c l v u s
  link : LinkSpace l v u
  leave : ∀ s, Invalid c l v u s → Blocks.Allowed c .restore s

theorem Plan.exit (p : Plan c l v u) (h : Invalid c l v u s) (slots : Slots u s) :
    Exit c u s := by
  have target := p.check.screen.entry.link
  simp only [Crypto.Kzg.BatchImages.X86_64.stackMemory] at target
  rw [Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance.savedLink] at target
  exact ⟨h.pc,h.bindings.sp,slots,h.image,h.live,h.toHeld.link p.link,target,p.leave s h⟩

structure Validated (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals)
    (s : Cpu) : Prop extends Completed c l v u ys s where
  slots : Slots u s

#print axioms early
#print axioms Invalid.reject
#print axioms Plan.exit
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
