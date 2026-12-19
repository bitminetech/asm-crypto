import Proofs.BlsFastVerify.RISCVBranches
import Proofs.BlsFastVerify.RISCVEntry
import Proofs.BlsFastVerify.Child
import Proofs.BlsAggregateKeys.RISCVSerial

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.RISCV64 (CPU Addr)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : CPU} {base : Addr} {k : Stack}

structure SumEntry (l : Layout) (msg : Input l.hash l.msg) (k : Stack)
    (base : Addr) (s : CPU) : Prop where
  landing : Landing l msg k base .aggregate s
  header : BlsAggregateKeys.RISCV64.header s = l.keys

theorem Landing.sum_entry (h : Landing l msg k base .aggregate s)
    (c : Contents l msg dst (memory s)) : SumEntry l msg k base s := by
  refine ⟨h,?_⟩
  have src : BlsAggregateKeys.RISCV64.listBase s = l.keys.base := h.actual.1
  rw [BlsAggregateKeys.RISCV64.header,src]
  exact c.header

theorem SumEntry.keys (h : SumEntry l msg k base s) :
    BlsAggregateKeys.RISCV64.list s = l.keys.keys (memory s) := by
  rw [BlsAggregateKeys.RISCV64.list,h.header]
  rfl

theorem SumEntry.publicPair (h : SumEntry l msg k base s) (g : SumEntry l msg k base t)
    (same : l.keys.keys (memory s) = l.keys.keys (memory t)) : BlsAggregateKeys.RISCV64.Public s t := by
  obtain ⟨src,out⟩ := h.landing.actual
  obtain ⟨src',out'⟩ := g.landing.actual
  exact ⟨h.landing.pc.trans g.landing.pc.symm,h.landing.sp.trans g.landing.sp.symm,
    src.trans src'.symm,out.trans out'.symm,h.header.trans g.header.symm,
    h.keys.trans (same.trans g.keys.symm),h.landing.link.trans g.landing.link.symm⟩

theorem SumEntry.result (h : SumEntry l msg k base s) (r : BlsAggregateKeys.RISCV64.Result s t) :
    Aggregated (l.keys.keys (memory s)) k (memory t) (t.reg 10#5) := by
  have dest : (BlsAggregateKeys.RISCV64.output s).base = k.body := h.landing.actual.2
  rw [← h.keys]
  refine ⟨r.code,?_⟩
  rw [← dest]
  exact r.value

theorem SumEntry.child (h : SumEntry l msg k base s)
    (frame : ∀ p, ¬(BlsAggregateKeys.RISCV64.sc s).exclusive p → t.mem.cells p = s.mem.cells p)
    (retained : Retained (memory s) (memory t)) :
    Child k 3264 (point k) (memory s) (memory t) := by
  have dest : BlsAggregateKeys.RISCV64.output s = point k :=
    congrArg (fun p => (⟨p,144⟩ : Region)) h.landing.actual.2
  have area : BlsAggregateKeys.RISCV64.fullStack s =
      HMACSHA256.stackRegion k.child 3264 := by
    rw [← h.landing.sp]
    rfl
  refine ⟨retained,?_⟩
  rw [← area,← dest]
  exact fun p stack out => frame p (fun bad => bad.elim stack out)

theorem SumEntry.returned (h : SumEntry l msg (stack a) base s) (r : BlsAggregateKeys.RISCV64.Result s t) :
    Active l msg (stack a) t ∧ t.pc = base + BitVec.ofNat 64 Wrapper.statusOffset ∧
      t.reg 22#5 = (stack a).body + 192#64 := by
  refine ⟨⟨?_, (r.savedRegs 2).trans h.landing.key,
    (r.savedRegs 3).trans h.landing.message,
    (r.savedRegs 4).trans h.landing.signature,
    (r.savedRegs 5).trans h.landing.work,
    (r.savedRegs 6).trans h.landing.output⟩,
    r.pc.trans h.landing.link,(r.savedRegs 7).trans h.landing.temp⟩
  rw [r.stack,h.landing.sp,Stack.child,show (stack a).link = 0 by rfl]
  simp

#print axioms Landing.sum_entry
#print axioms SumEntry.keys
#print axioms SumEntry.publicPair
#print axioms SumEntry.result
#print axioms SumEntry.child
#print axioms SumEntry.returned

end Crypto.BlsFastVerify.RISCV64.Stages
