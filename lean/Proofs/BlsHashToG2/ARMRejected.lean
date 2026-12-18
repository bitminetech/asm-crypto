import Proofs.BlsHashToG2.ARMResume
import Proofs.BlsHashToG2.ARMScanReplay

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.ARM64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : Arm64.State} {fast : Bool}


open EthLib.Cryptography.Bls (BlsError)
variable {err : BlsError}


def failedState (base : Address) (s : State) := s.setPC (base + 256#64)
def failedTrace (base : Address) (s a : State) :=
  branchEvents base s.sp false ++ Wrapper.returnEvents (base+256#64) s.sp (a.readReg64 .lr)

theorem Resumed.failure (h : Resumed l base fast a s) (p : Entry l msg dst base a)
    (fits : l.fits) (bad : BlsHashToG2Point.reference l.msg l.dst = .error err) :
    LinkedExecution (imageAt base) s (failedTrace base s a) (returned (failedState base s)) ∧
    Outcome l fast a (returned (failedState base s)) := by
  have code := worker_error h.answer bad
  have image := p.image _ h.view
  have branch := status_replay false s h.pc code image h.exit.live
  have x := h.exit
  have exit : Exit fast a (failedState base s) :=
    ⟨x.valid,x.stack,x.saved,x.aligned,x.live,x.read,x.platform,x.vectors,x.scalar,x.fpsr,x.threadPointer⟩
  have out := Answer.worker_failure p.inputs.room fits h.effect h.answer
    (by rw [code];decide)
  have release := Wrapper.release (base := base) .ok exit rfl image
  exact ⟨branch.append release,exit.outcome out⟩

theorem failure_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (fits : l.fits) (bad : BlsHashToG2Point.reference l.msg l.dst = .error err)
    (stack : a.sp = b.sp) (link : a.readReg64 .lr = b.readReg64 .lr)
    (x : Resumed l base fast a s) (y : Resumed l base fast b t) :
    ∃ e, List.length e = 9 ∧ LinkedExecution (imageAt base) s e (returned (failedState base s)) ∧
      LinkedExecution (imageAt base) t e (returned (failedState base t)) ∧
      Outcome l fast a (returned (failedState base s)) ∧ Outcome l fast b (returned (failedState base t)) := by
  obtain ⟨u,r⟩ := x.failure p fits bad
  obtain ⟨v,k⟩ := y.failure q fits bad
  have eq : failedTrace base s a = failedTrace base t b := by
    rw [failedTrace,failedTrace,x.exit.stack,y.exit.stack,stack,link]
  exact ⟨_,rfl,u,eq.symm ▸ v,r,k⟩

#print axioms Resumed.failure
#print axioms failure_pair

end Crypto.BlsHashToG2.ARM64.Stages
