import Proofs.BlsFastAggregateVerifyCached.X86Exit

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked


variable {short : Bool}

def departing (base : Val) (short : Bool) (s : Cpu) :=
  {report short s with rip := base + 1011#64}

theorem departing_ok (pc : s.rip = base + BitVec.ofNat 64 (reportOffset false)) :
    departing base false s = report false s := by
  have h : (report false s).rip = base + 1011#64 := report_pc pc
  unfold departing
  rw [← h]

def leaveEvents (base : Val) (short : Bool) :=
  reportEvents short base ++ if short then [(base+1034#64,back,[])] else []

theorem Ready.depart (p : Entry l msg dst base fast auth a) (h : Ready l base short a s) :
    LinkedReplay (profileWrapperFamily fast base) auth s (leaveEvents base short)
      (departing base short s) := by
  have load := p.image s h.answer.effect
  have first := report_replay short s h.pc h.live load p.code
  cases short
  · rw [departing_ok h.pc]
    simpa [leaveEvents] using first
  · have dest : canonical (base+1011#64) = true :=
      (p.code.code 1011 (by cases fast <;> decide +kernel)).1
    exact first.append (short_replay (report true s) (report_pc h.pc) h.live load p.code dest)

theorem Ready.exiting (p : Entry l msg dst base fast auth a) (h : Ready l base short a s) :
    Exit a (departing base short s) := by
  have e := h.exit p
  exact ⟨e.valid,e.stack,e.saved,e.live,e.link,e.target⟩

#print axioms departing_ok
#print axioms Ready.depart
#print axioms Ready.exiting

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
