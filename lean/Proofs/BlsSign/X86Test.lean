import Proofs.BlsSign.X86Parser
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
open Crypto.BlsXmd.ARM64 (Same)
open Crypto.X86_64 (byteView_read64)

theorem ParsedFrame.exit (p : Entry l msg dst base fast auth a) (h : ParsedFrame l msg a s) :
    Exit a s := by
  have link := p.link
  have k : Same (byteView a.mem) (byteView s.mem) (linkSlot a) :=
    fun q hit => h.data.frame.outside q (fun w => link.stack q ⟨w,hit⟩)
  refine ⟨p.inputs.room.smaller (by decide),h.stack,h.data.preserved,h.live,?_,link.target⟩
  rw [byteView_read64,byteView_read64]
  simpa [linkSlot,BlsXmd.ARM64.addr] using k.word link.valid 0 (by change 0+8 ≤ 8;decide)

def tested (s : Cpu) := execute (rootCheck false) s

structure Decided (l : Layout) (msg : Input l.child l.msg) (base : Address) (a s : Cpu) : Prop where
  frame : ParsedFrame l msg a s
  pc : s.rip = base + (if accepted (inputKey l a) then 43#64 else 134#64)
  status : s.regs.get .rax = if accepted (inputKey l a) then 0#64 else 4#64

theorem Parsed.decide_key (h : Parsed l msg base a s) (target : canonical (base+134#64) = true) :
    Decided l msg base a (tested s) := by
  have x := h.frame
  have route := route_status false s x.live (by rw [h.pc,BitVec.add_assoc];exact target)
  unfold tested
  refine ⟨⟨?_,?_,?_,?_,?_,route.live⟩,?_,?_⟩
  · rw [route.memory];exact x.data
  · rw [route.registers];exact x.stack
  · rw [route.registers];exact x.message
  · rw [route.registers];exact x.work
  · rw [route.registers];exact x.signature
  · rw [route.pc,h.pc,h.status,BitVec.add_assoc]
    cases accepted (inputKey l a) <;> rfl
  · rw [route.registers,h.status]

theorem Decided.reject (p : Entry l msg dst base fast auth a) (h : Decided l msg base a s)
    (bad : accepted (inputKey l a) = false) :
    s.rip = base + BitVec.ofNat 64 (Wrapper.returnOffset .ok) ∧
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

end Crypto.BlsSign.X86_64.Stages
