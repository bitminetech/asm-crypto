import Proofs.BlsFastAggregateVerifyCached.X86Denied

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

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


open EthLib.Cryptography.Bls (G1 Fp)
open Crypto.BlsXmd.X86_64 (rd Granted record)

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Shift
variable {q : G1 Fp}
open Crypto.X86_64 (byteView_read64)

structure Checking (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (fast : Bool) (a : Cpu) (n : Nat) (keys : KeyTable) (c : Cache)
    (p : G1 Fp) (s t : Cpu) : Prop where
  entry : Entered .core base fast s t
  resident : Resident l msg a n 0 s
  childStack : t.regs.get .rsp = (stack a).child
  first : t.regs.get .rdi = (stack a).body
  second : t.regs.get .rsi = msg.region.base
  third : t.regs.get .rdx = l.signature
  fourth : t.regs.get .rcx = l.scratch.base + 8#64
  fifth : t.regs.get .r8 = l.output
  data : SumState l (stack a) (memory a) keys c p (memory t)
  saved : Unchanged (memory s) (memory t) (stack a).localFrame

variable (h : CallAccess l msg dst base fast auth a) (z : Screened l msg base a keys n c point t) (finite : point.isInfinity = false)

include z finite in
theorem Screened.core_site : t.rip = base+BitVec.ofNat 64 CallSite.core.start := by
  rw [z.pc,finite]
  rfl

include z h finite in
theorem Screened.checking : Checking l msg base fast a n keys c point t (calling fast base .core t) := by
  have e : Entered .core base fast t (calling fast base .core t) :=
    h.called (z.core_site finite) z.resident.live
  have v := h.entry.inputs
  have frame := call_frame v e z.resident.sp
  refine ⟨e,z.resident,call_stack e z.resident.sp,e.first.trans z.resident.sp,
    ?_,?_,e.fourth.trans z.resident.regs.work,?_,frame.preserve v z.data,frame.localFrame v.room⟩
  · rw [e.second,CallSite.second,z.resident.sp,byteView_read64]
    exact z.resident.spills.message
  · rw [e.third,CallSite.third,z.resident.sp,byteView_read64]
    exact z.resident.spills.signature
  · rw [e.fifth,CallSite.fifth,z.resident.sp,byteView_read64]
    exact z.resident.spills.output

include z h finite in
theorem Screened.core_pair {y : Cpu} {m : Nat} (r : CallAccess l msg dst base fast right b)
    (other : Screened l msg base b keys m d point y) (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e, List.length e = 6 ∧
      Traverse fast base auth t e (calling fast base .core t) ∧ Traverse fast base right y e (calling fast base .core y) ∧
      Checking l msg base fast a n keys c point t (calling fast base .core t) ∧ Checking l msg base fast b m keys d point y (calling fast base .core y) := by
  obtain ⟨e,len,v,w⟩ := h.pair r .core z.data.effect other.data.effect
    (z.core_site finite) (other.core_site finite)
    z.resident.live other.resident.live z.resident.sp other.resident.sp same
  exact ⟨e,len,v,w,z.checking h finite,other.checking r finite⟩

#print axioms Screened.core_site
#print axioms Screened.checking
#print axioms Screened.core_pair

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
