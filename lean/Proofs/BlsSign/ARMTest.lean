import Proofs.BlsSign.ARMParser
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.ARM64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Arm64.State} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.BlsXmd.ARM64 (Same)
open Crypto.BlsXmd.ARM64 (vector_registers)

theorem ParsedFrame.exit (p : Entry l msg dst base a) (h : ParsedFrame l msg a s) :
    Exit fast a s := by
  exact ⟨p.inputs.room.smaller (by decide),h.stack,h.data.preserved,p.aligned,h.live,
    fun i => h.data.frame.access.reads _ _ (p.read i),h.platform,vector_registers h.vectors,
    fun _ => h.vectors,h.fpsr,h.threadPointer⟩

def tested (base : Address) (ok : Bool) (s : State) := s.setPC (base + BitVec.ofNat 64 (nextOffset false ok))

structure Decided (l : Layout) (msg : Input l.child l.msg) (base : Address) (a s : State) : Prop where
  frame : ParsedFrame l msg a s
  pc : s.pc = base + (if accepted (inputKey l a) then 64#64 else 148#64)
  status : s.readReg64 .x0 = if accepted (inputKey l a) then 0#64 else 4#64

theorem Parsed.decide_key (h : Parsed l msg base a s) :
    Decided l msg base a (tested base (accepted (inputKey l a)) s) := by
  have x := h.frame
  have frame (ok : Bool) : ParsedFrame l msg a (tested base ok s) :=
    ⟨x.data,x.stack,x.message,x.work,x.signature,x.live,x.platform,x.vectors,x.fpsr,x.threadPointer⟩
  have pc (ok : Bool) : (tested base ok s).pc = base + (if ok then 64#64 else 148#64) := by
    cases ok <;> rfl
  have status (ok : Bool) : (tested base ok s).readReg64 .x0 = s.readReg64 .x0 := rfl
  exact ⟨frame _,pc _,(status _).trans h.status⟩

theorem Decided.reject (p : Entry l msg dst base a) (h : Decided l msg base a s)
    (bad : accepted (inputKey l a) = false) :
    s.pc = base + BitVec.ofNat 64 (Wrapper.returnOffset .ok) ∧
    Exit fast a s ∧ Output l a s := by
  have code := h.status
  rw [bad] at code
  refine ⟨by rw [h.pc,bad];rfl,h.frame.exit p,?_⟩
  unfold Output
  rw [code]
  exact Answer.invalid_key p.inputs.room h.frame.data.frame (rejected_scalar bad)

#print axioms ParsedFrame.exit
#print axioms Parsed.decide_key
#print axioms Decided.reject

end Crypto.BlsSign.ARM64.Stages
