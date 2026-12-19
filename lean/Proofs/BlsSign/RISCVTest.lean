import Proofs.BlsSign.RISCVParser
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : CPU} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.BlsXmd.ARM64 (Same)

theorem ParsedFrame.exit (p : Entry l msg dst base a) (h : ParsedFrame l msg a s) :
    Exit a s := by
  exact ⟨p.inputs.room.smaller (by decide),h.stack,h.data.preserved,h.gp,h.tp⟩

def tested (s : CPU) := execute (rootCheck false) s

structure Decided (l : Layout) (msg : Input l.child l.msg) (base : Address) (a s : CPU) : Prop where
  frame : ParsedFrame l msg a s
  pc : s.pc = base + (if accepted (inputKey l a) then 46#64 else 112#64)
  status : s.reg 10#5 = if accepted (inputKey l a) then 0#64 else 4#64

theorem Parsed.decide_key (h : Parsed l msg base a s) :
    Decided l msg base a (tested s) := by
  have x := h.frame
  have route := route_status false s
  unfold tested
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [route.memory];exact x.data
  · rw [route.regs];exact x.stack
  · rw [route.regs];exact x.message
  · rw [route.regs];exact x.work
  · rw [route.regs];exact x.signature
  · rw [route.regs];exact x.gp
  · rw [route.regs];exact x.tp
  · have k : s.reg 10#5 = _ := h.status
    rw [route.pc,h.pc,k,BitVec.add_assoc]
    cases accepted (inputKey l a) <;> rfl
  · rw [route.regs];exact h.status

theorem Decided.reject (p : Entry l msg dst base a) (h : Decided l msg base a s)
    (bad : accepted (inputKey l a) = false) :
    s.pc = base + BitVec.ofNat 64 (Wrapper.returnOffset .ok) ∧
    Exit a s ∧ Output l a s := by
  have code := h.status
  rw [bad] at code
  refine ⟨by rw [h.pc,bad];rfl,h.frame.exit p,?_⟩
  unfold Output
  rw [code]
  exact Answer.invalid_key p.inputs.room h.frame.data.frame (rejected_scalar bad)

#print axioms ParsedFrame.exit
#print axioms Parsed.decide_key
#print axioms Decided.reject

end Crypto.BlsSign.RISCV64.Stages
