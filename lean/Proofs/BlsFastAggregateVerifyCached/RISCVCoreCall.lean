import Proofs.BlsFastAggregateVerifyCached.RISCVDenied

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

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


open EthLib.Cryptography.Bls (G1 Fp)
variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Shift
variable {q : G1 Fp}

structure Checking (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a : CPU) (n : Nat) (keys : KeyTable) (c : Cache)
    (p : G1 Fp) (s t : CPU) : Prop where
  entry : Entered .core base s t
  resident : Resident l msg a n 0 s
  childStack : t.reg 2#5 = (stack a).child
  first : t.reg 10#5 = (stack a).body
  second : t.reg 11#5 = msg.region.base
  third : t.reg 12#5 = l.signature
  fourth : t.reg 13#5 = l.scratch.base + 8#64
  fifth : t.reg 14#5 = l.output
  data : SumState l (stack a) (memory a) keys c p (memory t)
  saved : Unchanged (memory s) (memory t) (stack a).localFrame

variable (h : CallAccess l msg dst base a) (z : Screened l msg base a keys n c point t) (finite : point.isInfinity = false)

include z finite in
theorem Screened.core_site : t.pc = base+BitVec.ofNat 64 CallSite.core.start := by
  rw [z.pc,finite]
  rfl

include z h in
theorem Screened.checking : Checking l msg base a n keys c point t (calling base .core t) := by
  have e : Entered .core base t (calling base .core t) :=
    entered_effect .core base t
  have v := h.entry.inputs
  have frame := call_frame v e z.resident.sp
  refine ⟨e,z.resident,call_stack e z.resident.sp,e.first.trans z.resident.sp,
    ?_,?_,e.fourth.trans z.resident.regs.work,?_,frame.preserve v z.data,frame.localFrame v.room⟩
  · exact e.second.trans z.resident.regs.message
  · exact e.third.trans z.resident.regs.signature
  · exact e.fifth.trans z.resident.regs.output

include z h finite in
theorem Screened.core_pair {y : CPU} {m : Nat} (r : CallAccess l msg dst base b)
    (other : Screened l msg base b keys m d point y) :
    ∃ e, List.length e = 6 ∧
      Replay base t e (calling base .core t) ∧ Replay base y e (calling base .core y) ∧
      Checking l msg base a n keys c point t (calling base .core t) ∧ Checking l msg base b m keys d point y (calling base .core y) := by
  obtain ⟨e,len,v,w⟩ := h.pair r .core z.data.effect other.data.effect
    (z.core_site finite) (other.core_site finite)
  exact ⟨e,len,v,w,z.checking h,other.checking r⟩

#print axioms Screened.core_site
#print axioms Screened.checking
#print axioms Screened.core_pair

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
