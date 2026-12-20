import Proofs.BlsFastAggregateVerifyCached.RISCVExit

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

attribute [local irreducible] start checked


variable {short : Bool}

def departing (base : Addr) (short : Bool) (s : CPU) :=
  {report short s with pc := base + 430#64}

theorem departing_ok (pc : s.pc = base + BitVec.ofNat 64 (reportOffset false)) :
    departing base false s = report false s := by
  have h : (report false s).pc = base + 430#64 := report_pc pc
  unfold departing
  rw [← h]

def leaveEvents (base : Addr) (short : Bool) :=
  reportEvents short base ++ if short then [[Access.fetch (base+462#64) 2]] else []

theorem Ready.depart (p : Entry l msg dst base a) (h : Ready l base short a s) :
    Replay base s (leaveEvents base short) (departing base short s) := by
  have load := p.image s h.answer.effect
  have code := p.code s h.answer.effect
  have first := report_replay short s h.pc load code
  cases short
  · rw [departing_ok h.pc]
    simpa [leaveEvents] using first
  · exact first.append (short_replay (report true s) (report_pc h.pc)
      (p.image (report true s) h.answer.effect) (p.code (report true s) h.answer.effect))

theorem Ready.exiting (p : Entry l msg dst base a) (h : Ready l base short a s) :
    Exit a (departing base short s) := by
  have e := h.exit p
  exact ⟨e.valid,e.stack,e.saved,e.gp,e.tp⟩

#print axioms departing_ok
#print axioms Ready.depart
#print axioms Ready.exiting

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
