import Proofs.KzgVerifyCellKzgProofBatch.InterpolationSpace
import Proofs.KzgVerifyCellKzgProofBatch.ARMResetSetup

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Reset
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.G1Lincomb.ARM64 (Events)
open Table (Prefix)
open Accumulator (area)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values}
  {s t u w : State} {log : Events}

structure Start (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (u s : State) : Prop where
  prior : Shift.Done c l v p y u s
  grants : supply c 128 (setup s)

attribute [local irreducible] setup

theorem Start.path (h : Start c l v p y u s) :
    Path c s (decodedEvents (code .setup) s) (setup s) := by
  have live := (setup_effect s).1.2.2.2.2.2.2.2.2.2.trans h.prior.live
  unfold setup at live ⊢
  exact replay .setup s h.prior.pc h.prior.image live

theorem Start.cursor (h : Start c l v p y u s) :
    Cursor c (area l v).base 128 (setup s) := by
  obtain ⟨keep,_,dst,count,_,pc⟩ := setup_effect s
  refine ⟨?_,Blocks.keep h.path h.prior.image,keep.2.2.2.2.2.2.2.2.2.trans h.prior.live,?_,?_,by decide⟩
  · rw [pc,h.prior.pc,BitVec.add_assoc]; rfl
  · rw [dst,h.prior.bank.work,Accumulator.base]; rfl
  · rw [count]; rfl

#print axioms Start.path
#print axioms Start.cursor
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Reset
