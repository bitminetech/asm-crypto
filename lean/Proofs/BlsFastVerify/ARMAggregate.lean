import Proofs.BlsFastVerify.ARMBranches
import Proofs.BlsFastVerify.ARMEntry
import Proofs.BlsFastVerify.Child
import Proofs.BlsAggregateKeys.ARMSerial

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open Arm64 (State)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : State} {base : Address} {k : Stack}

structure SumEntry (l : Layout) (msg : Input l.hash l.msg) (k : Stack)
    (base : Address) (s : State) : Prop where
  landing : Landing l msg k base .aggregate s
  header : BlsAggregateKeys.ARM64.header s = l.keys

theorem Landing.sum_entry (h : Landing l msg k base .aggregate s)
    (c : Contents l msg dst (memory s)) : SumEntry l msg k base s := by
  refine ⟨h,?_⟩
  have src : BlsAggregateKeys.ARM64.listBase s = l.keys.base := h.actual.1
  rw [BlsAggregateKeys.ARM64.header,src]
  exact c.header

theorem SumEntry.keys (h : SumEntry l msg k base s) :
    BlsAggregateKeys.ARM64.list s = l.keys.keys (memory s) := by
  rw [BlsAggregateKeys.ARM64.list,h.header]
  rfl

theorem SumEntry.publicPair (h : SumEntry l msg k base s) (g : SumEntry l msg k base t)
    (same : l.keys.keys (memory s) = l.keys.keys (memory t)) : BlsAggregateKeys.ARM64.Public s t := by
  obtain ⟨src,out⟩ := h.landing.actual
  obtain ⟨src',out'⟩ := g.landing.actual
  exact ⟨h.landing.pc.trans g.landing.pc.symm,h.landing.sp.trans g.landing.sp.symm,
    src.trans src'.symm,out.trans out'.symm,h.header.trans g.header.symm,
    h.keys.trans (same.trans g.keys.symm),h.landing.link.trans g.landing.link.symm⟩

theorem SumEntry.result (h : SumEntry l msg k base s) (r : BlsAggregateKeys.ARM64.Result s t) :
    Aggregated (l.keys.keys (memory s)) k (memory t) (t.readReg64 .x0) := by
  have dest : (BlsAggregateKeys.ARM64.output s).base = k.body := h.landing.actual.2
  rw [← h.keys]
  refine ⟨r.status,?_⟩
  rw [← dest]
  exact r.post.value

theorem SumEntry.child (h : SumEntry l msg k base s)
    (r : BlsAggregateKeys.ARM64.Result s t)
    (retained : Retained (memory s) (memory t)) :
    Child k 3168 (point k) (memory s) (memory t) := by
  have dest : BlsAggregateKeys.ARM64.output s = point k :=
    congrArg (fun p => (⟨p,144⟩ : Region)) h.landing.actual.2
  have area : (BlsAggregateKeys.ARM64.layoutAt s).area =
      HMACSHA256.stackRegion k.child 3168 := by
    rw [← h.landing.sp]
    rfl
  refine ⟨retained,?_⟩
  rw [← area,← dest]
  exact r.post.frame

theorem SumEntry.returned (h : SumEntry l msg (stack a) base s) (r : BlsAggregateKeys.ARM64.Result s t) :
    Active l msg (stack a) t ∧ t.pc = base + BitVec.ofNat 64 Wrapper.statusOffset ∧
      t.readReg64 .x24 = (stack a).body := by
  refine ⟨⟨?_, (r.saved 2).trans h.landing.key,
    (r.saved 3).trans h.landing.message,
    (r.saved 4).trans h.landing.signature,
    (r.saved 5).trans h.landing.work,
    (r.saved 6).trans h.landing.output,r.live⟩,
    r.pc.trans h.landing.link,(r.saved 7).trans h.landing.temp⟩
  rw [r.stackRestored,h.landing.sp,Stack.child,show (stack a).link = 0 by rfl]
  simp

#print axioms Landing.sum_entry
#print axioms SumEntry.keys
#print axioms SumEntry.publicPair
#print axioms SumEntry.result
#print axioms SumEntry.child
#print axioms SumEntry.returned

end Crypto.BlsFastVerify.ARM64.Stages
