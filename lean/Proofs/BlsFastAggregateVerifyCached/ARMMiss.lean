import Proofs.BlsG1Uncompress.ARMInvocation
import Proofs.BlsG1Uncompress.ARMBytes
import Proofs.BlsFastAggregateVerifyCached.ARMPush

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
open Crypto.BlsG1Uncompress.ARM64 (inputBytes input)

structure Validating (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (fast : Bool) (a : State) (n i left : Nat) (keys : KeyTable) (c : Cache)
    (p : G1 Fp) (s t : State) : Prop where
  entry : Entered .validate base s t
  resident : Resident l msg fast a (n+1) left s
  cache : s.readReg64 .x28 = (l.table.slot i).base
  key : s.readReg64 .x27 = (l.table.input i).base
  childStack : t.sp = (stack a).child
  input : t.readReg64 .x0 = (l.table.input i).base
  output : t.readReg64 .x1 = (temporary (stack a)).base
  bytes : inputBytes t = keys i
  data : SumState l (stack a) (memory a) keys c p (memory t)
  saved : Unchanged (memory s) (memory t) (stack a).localFrame

variable (h : CallAccess l msg dst base a) (g : LoopTop l msg base fast a keys n (i::tail) point c s) (ok : i < l.table.count)
  (z : AtProbe l msg base fast a n i (i::tail).length keys c s t) (cold : ¬(c i).hit (keys i))

include z cold in
theorem AtProbe.miss_site : t.pc = base+BitVec.ofNat 64 CallSite.validate.start := by
  rw [z.pos,if_neg cold]
  rfl

include z h g ok cold in
theorem AtProbe.validating :
    Validating l msg base fast a n i (i::tail).length keys c point t (calling base .validate t) := by
  have e : Entered .validate base t (calling base .validate t) :=
    entered_effect .validate base t (z.miss_site cold)
  have d := g.data
  rw [← z.mem] at d
  have v := h.entry.inputs
  have frame := call_frame v e z.resident.sp
  have keep := frame.preserve v d
  have key : (calling base .validate t).readReg64 .x0 = (l.table.input i).base := e.first.trans z.input
  refine ⟨e,z.resident,z.entry,z.input,call_stack e z.resident.sp,key,?_,?_,keep,frame.localFrame v.room⟩
  · rw [e.second,CallSite.second,z.resident.sp]
    rfl
  · rw [inputBytes,BlsG1Uncompress.ARM64.input,key]
    exact keep.table.key i ⟨Table.member_of_drop g.progress,ok⟩

include z h g ok cold in
theorem AtProbe.miss_pair {x y : State} (q : CallAccess l msg dst base b)
    (u : LoopTop l msg base fast b keys n (i::tail) point d x) (other : AtProbe l msg base fast b n i (i::tail).length keys d x y)
    (miss : ¬(d i).hit (keys i)) (same : a.sp = b.sp) :
    ∃ e, List.length e = 3 ∧
      LinkedExecution (imageAt base) t e (calling base .validate t) ∧ LinkedExecution (imageAt base) y e (calling base .validate y) ∧
      Validating l msg base fast a n i (i::tail).length keys c point t (calling base .validate t) ∧
      Validating l msg base fast b n i (i::tail).length keys d point y (calling base .validate y) := by
  have p := g.data.effect
  have r := u.data.effect
  rw [← z.mem] at p
  rw [← other.mem] at r
  obtain ⟨e,len,v,w⟩ := h.pair q .validate p r (z.miss_site cold) (other.miss_site miss)
    z.resident.live other.resident.live z.resident.sp other.resident.sp same
  exact ⟨e,len,v,w,z.validating h g ok cold,other.validating q u ok miss⟩

#print axioms AtProbe.miss_site
#print axioms AtProbe.validating
#print axioms AtProbe.miss_pair

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
