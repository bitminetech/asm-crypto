import Proofs.BlsSign.X86Rejected
import Proofs.BlsSign.X86MulNative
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
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsG2Double (pointRegion readPoint)
open Crypto.BlsSign.X86_64.Multiplier (mul_path mulRoute mul_count mul_public)

structure MulEffect (s t : Cpu) : Prop where
  result : BlsG2Mul.Holds (byteView t.mem) (BlsG2Mul.Standard.X86_64.output s)
    (BlsG2Mul.reference (BlsG2Mul.Standard.X86_64.inputScalar s) (BlsG2Mul.Standard.X86_64.inputPoint s))
  access : Retained (byteView s.mem) (byteView t.mem)
  outside : ∀ p, ¬(pointRegion (BlsG2Mul.Standard.X86_64.output s)).Contains p →
    ¬(stackRegion (s.regs.get .rsp) 2616).Contains p → (byteView t.mem).cells p = (byteView s.mem).cells p
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  output : t.regs.get .r13 = s.regs.get .r13
  slot : t.regs.get .r14 = s.regs.get .r14
  live : t.ms = none
  platform : Crypto.X86_64.platformState t = Crypto.X86_64.platformState s

structure MulRun (c : BlsG2Mul.Standard.X86_64.Resources base) (e : List Event) (t : Cpu) : Prop where
  path : BlsG2Mul.Standard.X86_64.Path c.cpu (BlsG2Mul.Standard.X86_64.clip c).authority c.cpu e t
  route : mulRoute c t e
  effect : MulEffect c.cpu t

variable {c d : BlsG2Mul.Standard.X86_64.Resources base} {e f : List Event}

theorem mul_run (c : BlsG2Mul.Standard.X86_64.Resources base) :
    ∃ t e, MulRun c e t := by
  obtain ⟨t,e,path,route,h⟩ := mul_path c
  refine ⟨t,e,path,route,h.value,BlsHashToG2Point.X86_64.Stages.byte_retained _ _,?_,
    h.caller.pc,h.caller.stack,h.caller.saved 3,h.caller.saved 4,h.caller.live,path.platform⟩
  intro p o k
  have same : t.mem.read p = c.cpu.mem.read p := h.outside p (not_or.mpr ⟨o,k⟩)
  change some (none,t.mem.read p) = some (none,c.cpu.mem.read p)
  rw [same]

theorem MulRun.length (h : MulRun c e s) : e.length = BlsG2Mul.Standard.X86_64.stepsBound :=
  mul_count h.route

theorem mul_pair (c d : BlsG2Mul.Standard.X86_64.Resources base)
    (same : BlsG2Mul.Standard.X86_64.Same c.cpu d.cpu) :
    ∃ s t e, e.length = BlsG2Mul.Standard.X86_64.stepsBound ∧ MulRun c e s ∧ MulRun d e t := by
  obtain ⟨s,e,h⟩ := mul_run c
  obtain ⟨t,f,k⟩ := mul_run d
  have eq := mul_public h.route k.route same
  subst f
  exact ⟨s,t,e,h.length,h,k⟩

#print axioms mul_run
#print axioms MulRun.length
#print axioms mul_pair

end Crypto.BlsSign.X86_64.Stages
