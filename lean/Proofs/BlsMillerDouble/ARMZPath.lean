import Proofs.BlsMillerDouble.ARMScan
import Proofs.BlsG1Neg.ARM64CopyTrace

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
namespace Crypto.BlsMillerDouble.ARM64

open Crypto.BlsMiller (Layout)
open Crypto.BlsMiller.ARM64 (Path Trace replay_main)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted addImm)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsG2Double.ARM64 (observed)
open Crypto.BlsFp6Mul.ARM64 (keepPlatform)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Arm64 (State)

def copiedZ (s : State) := runDecoded copyZ s
def zEvents (s : State) := decodedEvents copyZ s

variable {base : Word} {l : Layout} {own : Nat} {s t : State}

theorem z_frame (s : State) : RegisterFrame keepPlatform s (copiedZ s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

theorem z_replay (a : Ready base l own s 588) :
    Replay (program base) s copyZ (zEvents s) (copiedZ s) := by
  have done := finite_finish a.ctx.memory a.pointers a.ctx.bounds.kind
  obtain ⟨es,r⟩ := fragment_replay (bytes := Image.arm64Instructions) exact_fragments.2.2.1 a.pc
    (a.ctx.code .main) (done.2.2.2.trans a.live)
  rw [observed r] at r
  exact r

theorem z_path (a : Ready base l own s 588) : Path false base s (zEvents s) (copiedZ s) :=
  replay_main (k := false) (base := base) (z_replay a) (checkStraightLine_permitted exact_fragments.2.2.1)


open Crypto.BlsG1Neg.ARM64 (pairCode WordGrants series_events pairEventsSeries)
open Crypto.BlsMiller (word_reads word_writes)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.ARM64.Imported (instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents_append)

private theorem setup_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents copyArgs s = decodedEvents copyArgs t := by
  simp (config := {decide := true}) [copyArgs,decodedEvents,instructionObservation,dataAccesses,
    addImm,Arm64.execInstWithSvc,Arm64.execAddSubImm,Arm64.evalAddSub,State.readReg,
    State.writeReg,State.writeReg64,State.advancePC,pc,sp]

private theorem events_z (a : Ready base l own s 588) :
    zEvents s = decodedEvents copyArgs s ++
      pairEventsSeries 6 (base + 588#64 + 8#64) l.work (l.work + 672#64) (l.t + 192#64) := by
  have shape : copyZ = copyArgs ++ pairCode 6 := by decide +kernel
  have g := a.ctx.memory
  have fit : l.fits .w7 := by
    change 672 + 96 ≤ if l.addition then 672 else 768
    rw [a.ctx.bounds.kind]
    decide
  have dst : l.fits .z := by change 192 + 96 ≤ 288; decide
  let u := runDecoded copyArgs s
  have set := copy_setup a.pointers
  have grants : WordGrants u.mem (u.readReg64 .x11) (u.readReg64 .x12) 12 := by
    change WordGrants (runDecoded copyArgs s).mem (pairSource (runDecoded copyArgs s))
      (pairTarget (runDecoded copyArgs s)) 12
    rw [set.memory,set.source,set.target]
    intro i h
    exact ⟨word_reads (m := s.mem) (n := 12) (Layout.slot_valid g.space.valid fit)
      (g.read_slot fit (by decide)) (by change 96 ≤ 96; decide) ⟨i,h⟩,
      word_writes (m := s.mem) (n := 12) (Layout.slot_valid g.space.valid dst)
      (g.write_slot dst (by decide)) (by change 96 ≤ 96; decide) ⟨i,h⟩⟩
  rw [zEvents,shape,decodedEvents_append,series_events 6 u grants]
  change _ ++ pairEventsSeries 6 (runDecoded copyArgs s).pc (runDecoded copyArgs s).sp
    (pairSource (runDecoded copyArgs s)) (pairTarget (runDecoded copyArgs s)) = _
  rw [set.pc,set.stack,set.source,set.target,a.pc,a.pointers.sp]
  rfl

theorem z_public (a : Ready base l own s 588) (b : Ready base l own t 588) :
    zEvents s = zEvents t := by
  rw [events_z a,events_z b,setup_public (a.pc.trans b.pc.symm) (a.pointers.sp.trans b.pointers.sp.symm)]

#print axioms z_frame
#print axioms z_replay
#print axioms z_path
#print axioms z_public

end Crypto.BlsMillerDouble.ARM64
