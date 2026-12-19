import Proofs.BlsSign.X86Test
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.X86_64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open X86
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsXmd.X86_64 (rd)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Cpu} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
variable {auth : Authority}
open Crypto.X86_64 (byteView_read64)

theorem ParsedFrame.shorter_iff (p : Entry l msg dst base fast auth a) (h : ParsedFrame l msg a s) :
    (capacity s).toNat < (needed s).toNat ↔ ¬l.fits := by
  have i := p.inputs
  have c := i.contents.saved i.room i.msgAway i.dstAway h.data.frame
  unfold capacity needed
  rw [h.message,h.work,byteView_read64,byteView_read64]
  exact shorter i.room.valid c.capacity c.needed

theorem ParsedFrame.gate (h : ParsedFrame l msg a s) :
    ParsedFrame l msg a (afterGate s) := by
  refine ⟨h.data,?_,?_,?_,?_,h.live⟩
  · simpa (config := {decide := true}) [afterGate,Regs.get_set_ne] using h.stack
  · simpa (config := {decide := true}) [afterGate,Regs.get_set_ne] using h.message
  · simpa (config := {decide := true}) [afterGate,Regs.get_set_ne] using h.work
  · simpa (config := {decide := true}) [afterGate,Regs.get_set_ne] using h.signature

theorem Decided.at_gate (h : Decided l msg base a s) (ok : accepted (inputKey l a) = true) :
    s.rip = base + 43#64 := by rw [h.pc,ok];rfl

theorem Decided.small_pc (p : Entry l msg dst base fast auth a) (h : Decided l msg base a s)
    (ok : accepted (inputKey l a) = true) (small : ¬l.fits) :
    (afterGate s).rip = base + BitVec.ofNat 64 (Wrapper.reportOffset .short) := by
  simp only [afterGate,if_pos ((h.frame.shorter_iff p).mpr small),h.at_gate ok,BitVec.add_assoc]
  rfl

theorem Decided.next_pc (p : Entry l msg dst base fast auth a) (h : Decided l msg base a s)
    (ok : accepted (inputKey l a) = true) (fits : l.fits) :
    (afterGate s).rip = base + BitVec.ofNat 64 CallSite.point.start := by
  have enough := mt (h.frame.shorter_iff p).mp (not_not.mpr fits)
  simp only [afterGate,if_neg enough,h.at_gate ok,BitVec.add_assoc]
  rfl

#print axioms ParsedFrame.shorter_iff
#print axioms ParsedFrame.gate
#print axioms Decided.at_gate
#print axioms Decided.small_pc
#print axioms Decided.next_pc

end Crypto.BlsSign.X86_64.Stages
