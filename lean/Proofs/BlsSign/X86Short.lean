import Proofs.BlsSign.X86Capacity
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

theorem ParsedFrame.reported (h : ParsedFrame l msg a s) (r : Report) :
    ParsedFrame l msg a (report r s) := by
  refine ⟨h.data,?_,?_,?_,?_,h.live⟩
  · simpa (config := {decide := true}) [report,Regs.get_set_ne] using h.stack
  · simpa (config := {decide := true}) [report,Regs.get_set_ne] using h.message
  · simpa (config := {decide := true}) [report,Regs.get_set_ne] using h.work
  · simpa (config := {decide := true}) [report,Regs.get_set_ne] using h.signature

theorem Decided.short (p : Entry l msg dst base fast auth a) (h : Decided l msg base a s)
    (ok : accepted (inputKey l a) = true) (small : ¬l.fits) :
    Exit a (report .short (afterGate s)) ∧ Output l a (report .short (afterGate s)) := by
  have x := h.frame.gate.reported .short
  obtain ⟨k,valid,_⟩ := accepted_scalar ok
  refine ⟨x.exit p,?_⟩
  have code : (report .short (afterGate s)).regs.get .rax = 1#64 := by
    simp only [report,Regs.get_set_same];rfl
  unfold Output
  rw [code]
  exact Answer.insufficient p.inputs.room x.data.frame valid small

#print axioms ParsedFrame.reported
#print axioms Decided.short

end Crypto.BlsSign.X86_64.Stages
