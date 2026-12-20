import Proofs.BlsFastAggregateVerifyCached.ARMDenied

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
open Wrapper (hinted)
variable {fast : Bool}

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Shift
variable {q : G1 Fp}

structure Checking (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (fast : Bool) (a : State) (n : Nat) (keys : KeyTable) (c : Cache)
    (p : G1 Fp) (s t : State) : Prop where
  entry : Entered .core base s t
  resident : Resident l msg fast a n 0 s
  childStack : t.sp = (stack a).child
  first : t.readReg64 .x0 = (stack a).body
  second : t.readReg64 .x1 = msg.region.base
  third : t.readReg64 .x2 = l.signature
  fourth : t.readReg64 .x3 = l.scratch.base + 8#64
  fifth : t.readReg64 .x4 = l.output
  data : SumState l (stack a) (memory a) keys c p (memory t)
  saved : Unchanged (memory s) (memory t) (stack a).localFrame

variable (h : CallAccess l msg dst base a) (z : Screened l msg base fast a keys n c point t) (finite : point.isInfinity = false)

include z finite in
theorem Screened.core_site : t.pc = base+BitVec.ofNat 64 CallSite.core.start := by
  rw [z.pc,finite]
  rfl

include z h finite in
theorem Screened.checking : Checking l msg base fast a n keys c point t (calling base .core t) := by
  have e : Entered .core base t (calling base .core t) :=
    entered_effect .core base t (z.core_site finite)
  have v := h.entry.inputs
  have frame := call_frame v e z.resident.sp
  refine ⟨e,z.resident,call_stack e z.resident.sp,e.first.trans z.resident.sp,
    ?_,?_,e.fourth.trans z.resident.regs.work,?_,frame.preserve v z.data,frame.localFrame v.room⟩
  · exact e.second.trans z.resident.regs.message
  · exact e.third.trans z.resident.regs.signature
  · exact e.fifth.trans z.resident.regs.output

include z h finite in
theorem Screened.core_pair {y : State} {m : Nat} (r : CallAccess l msg dst base b)
    (other : Screened l msg base fast b keys m d point y) (same : a.sp = b.sp) :
    ∃ e, List.length e = 6 ∧
      LinkedExecution (imageAt base) t e (calling base .core t) ∧ LinkedExecution (imageAt base) y e (calling base .core y) ∧
      Checking l msg base fast a n keys c point t (calling base .core t) ∧ Checking l msg base fast b m keys d point y (calling base .core y) := by
  obtain ⟨e,len,v,w⟩ := h.pair r .core z.data.effect other.data.effect
    (z.core_site finite) (other.core_site finite)
    z.resident.live other.resident.live z.resident.sp other.resident.sp same
  exact ⟨e,len,v,w,z.checking h finite,other.checking r finite⟩

#print axioms Screened.core_site
#print axioms Screened.checking
#print axioms Screened.core_pair

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
