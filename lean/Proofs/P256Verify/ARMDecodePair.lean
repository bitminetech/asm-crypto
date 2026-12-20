import Proofs.P256Verify.ARMReturning
import Proofs.P256Verify.ARMDecodeStart

namespace Crypto.P256.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)

open Crypto.P256.PointLoad.ARM64 (clipped inputAt outputAt)

structure Decoded (base : BitVec 64) (s : State) (events : List Crypto.ARM64.Imported.InstructionObservation) (t : State) : Prop where
  start : DecodeStart base s
  run : LinkedExecution (PointLoad.ARM64.imageAt (liftBase base)) (liftStart s) events t
  finish : ECDH.ARM64.LoadedPeer (liftBase base) (liftStart s) t
  cost : events.length ≤ 2300

attribute [local irreducible] liftStart entrance initialKey
variable {base s t}

theorem DecodeStart.paired (h : DecodeStart base s) (g : DecodeStart base t)
    (stack : s.sp = t.sp) (input : s.readReg64 .x0 = t.readReg64 .x0)
    (key : initialKey s = initialKey t) :
    ∃ u v tr, Decoded base s tr u ∧ Decoded base t tr v := by
  obtain ⟨l,hl⟩ := h.child
  obtain ⟨r,hr⟩ := g.child
  have sp : localSP s = localSP t := by rw [localSP,localSP,stack]
  have pub : PointLoad.ARM64.SamePublic (clipped l) (clipped r) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · change (inputAt l.cpu).base = (inputAt r.cpu).base
      rw [hl,hr,h.input,g.input];exact input
    · change (outputAt l.cpu).base = (outputAt r.cpu).base
      rw [hl,hr,h.output,g.output,sp]
    · change l.cpu.sp = r.cpu.sp
      rw [hl,hr,h.sp,g.sp,sp]
    · change l.cpu.readReg64 .lr = r.cpu.readReg64 .lr
      rw [hl,hr]
      exact h.called.link.trans g.called.link.symm
    · change PointLoad.ARM64.initialKey (clipped l).cpu = PointLoad.ARM64.initialKey (clipped r).cpu
      rw [ECDH.ARM64.clipped_key,ECDH.ARM64.clipped_key,hl,hr]
      exact h.key.trans (key.trans g.key.symm)
  obtain ⟨ev,u,v,p,q,lu,rv,bound⟩ := paired_loader pub (by change l.cpu.readReg64 .lr = _;rw [hl,h.called.link,BitVec.add_assoc];rfl)
  obtain ⟨left,px,fx⟩ := Loader.restore_peer l p lu
  obtain ⟨right,py,fy⟩ := Loader.restore_peer r q rv
  rw [hl] at px fx
  rw [hr] at py fy
  exact ⟨_,_,ev,⟨h,px,fx,bound⟩,⟨g,py,fy,bound⟩⟩

end Crypto.P256.Verify.ARM64
