import Proofs.BlsFastAggregateVerifyCached.ARMExit

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

attribute [local irreducible] start checked



variable {fast : Bool}

variable {short : Bool}

def departing (base : Address) (short : Bool) (s : State) :=
  {report short s with pc := base + 668#64}

theorem departing_ok (pc : s.pc = base + BitVec.ofNat 64 (reportOffset false)) :
    departing base false s = report false s := by
  have h : (report false s).pc = base + 668#64 := report_pc pc
  unfold departing
  rw [← h]

def leaveEvents (base top : Address) (short : Bool) :=
  reportEvents short base top ++
    if short then [⟨base+704#64,base+668#64,top,top,[]⟩] else []

theorem Ready.depart (p : Entry l msg dst base a) (h : Ready l base fast short a s) :
    LinkedExecution (imageAt base) s (leaveEvents base s.sp short) (departing base short s) := by
  have load := p.image s h.answer.effect
  have first := report_replay short s h.pc load h.live
  cases short
  · rw [departing_ok h.pc]
    simpa [leaveEvents] using first
  · exact first.append (short_replay (report true s) (report_pc h.pc) load h.live)

theorem Ready.exiting (p : Entry l msg dst base a) (h : Ready l base fast short a s) :
    Exit fast a (departing base short s) := by
  have e := h.exit p
  exact ⟨e.valid,e.stack,e.saved,e.aligned,e.live,e.read,e.platform,e.vectors,e.scalar,e.fpsr,e.threadPointer⟩

#print axioms departing_ok
#print axioms Ready.depart
#print axioms Ready.exiting

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
