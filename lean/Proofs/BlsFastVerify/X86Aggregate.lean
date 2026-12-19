import Proofs.BlsFastVerify.X86Branches
import Proofs.BlsFastVerify.X86Entry
import Proofs.BlsFastVerify.Child
import Proofs.BlsAggregateKeys.X86Serial

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open X86
open Crypto.X86_64 (byteView)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : Cpu} {base : Val} {k : Stack} {fast : Bool}

structure SumEntry (l : Layout) (msg : Input l.hash l.msg) (k : Stack) (fast : Bool)
    (base : Val) (s : Cpu) : Prop where
  landing : Landing l msg k fast base .aggregate s
  header : BlsAggregateKeys.X86_64.header s = l.keys

theorem Landing.sum_entry (h : Landing l msg k fast base .aggregate s)
    (c : Contents l msg dst (memory s)) : SumEntry l msg k fast base s := by
  refine ⟨h,?_⟩
  have src : BlsAggregateKeys.X86_64.listBase s = l.keys.base := h.actual.1
  rw [BlsAggregateKeys.X86_64.header,src]
  exact c.header

theorem SumEntry.keys (h : SumEntry l msg k fast base s) :
    BlsAggregateKeys.X86_64.list s = l.keys.keys (memory s) := by
  rw [BlsAggregateKeys.X86_64.list,h.header]
  rfl

theorem SumEntry.publicPair (h : SumEntry l msg k fast base s) (g : SumEntry l msg k fast base t)
    (same : l.keys.keys (memory s) = l.keys.keys (memory t)) : BlsAggregateKeys.X86_64.Public s t := by
  obtain ⟨src,out⟩ := h.landing.actual
  obtain ⟨src',out'⟩ := g.landing.actual
  exact ⟨h.landing.sp.trans g.landing.sp.symm,
    src.trans src'.symm,out.trans out'.symm,h.header.trans g.header.symm,
    h.keys.trans (same.trans g.keys.symm),h.landing.link.trans g.landing.link.symm⟩

theorem SumEntry.result (h : SumEntry l msg k fast base s) (r : BlsAggregateKeys.X86_64.Result s t) :
    Aggregated (l.keys.keys (memory s)) k (memory t) (t.regs.get .rax) := by
  have dest : (BlsAggregateKeys.X86_64.output s).base = k.body := h.landing.actual.2
  rw [← h.keys]
  refine ⟨r.status,?_⟩
  rw [← dest]
  exact r.post.value

theorem SumEntry.child (h : SumEntry l msg k fast base s)
    (r : BlsAggregateKeys.X86_64.Result s t)
    (retained : Retained (memory s) (memory t)) :
    Child k 3000 (point k) (memory s) (memory t) := by
  have dest : BlsAggregateKeys.X86_64.output s = point k :=
    congrArg (fun p => (⟨p,144⟩ : Region)) h.landing.actual.2
  have area : (BlsAggregateKeys.X86_64.layoutAt s).area =
      HMACSHA256.stackRegion k.child 3000 := by
    rw [← h.landing.sp]
    rfl
  refine ⟨retained,?_⟩
  rw [← area,← dest]
  exact r.post.frame

theorem SumEntry.returned (h : SumEntry l msg (stack a) fast base s) (r : BlsAggregateKeys.X86_64.Result s t) :
    Active l msg (stack a) t ∧ t.rip = base + BitVec.ofNat 64 Wrapper.statusOffset ∧
      t.regs.get .r15 = (stack a).body := by
  refine ⟨⟨?_, (r.abi.saved 0).trans h.landing.key,
    (r.abi.saved 1).trans h.landing.message,
    (r.abi.saved 2).trans h.landing.signature,
    (r.abi.saved 3).trans h.landing.work,
    (r.abi.saved 4).trans h.landing.output,r.abi.live⟩,
    r.abi.returnPC.trans h.landing.link,(r.abi.saved 5).trans h.landing.temp⟩
  rw [r.abi.stack,h.landing.sp,Stack.child,show (stack a).link = 8 by rfl]
  bv_omega

#print axioms Landing.sum_entry
#print axioms SumEntry.keys
#print axioms SumEntry.publicPair
#print axioms SumEntry.result
#print axioms SumEntry.child
#print axioms SumEntry.returned

end Crypto.BlsFastVerify.X86_64.Stages
