import Proofs.BlsFastVerify.RISCVEntry
import Proofs.BlsFastVerify.RISCVBranches
import Proofs.BlsFastVerify.Child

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

open Wrapper
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] start

def returnOffset : Nat := 86

structure Progress (l : Layout) (msg : Input l.hash l.msg) (base : Addr)
    (a s : CPU) (off : Nat) : Prop where
  active : Active l msg (stack a) s
  pc : s.pc = base + BitVec.ofNat 64 off
  trail : Trail l (stack a) (memory (start a)) (memory s)

structure SumDone (l : Layout) (msg : Input l.hash l.msg) (base : Addr)
    (a s : CPU) : Prop extends Progress l msg base a s statusOffset where
  temp : s.reg 22#5 = (stack a).body + 192#64
  zero : (memory s).read64 l.valid = 0
  result : Aggregated (l.keys.keys (memory a)) (stack a) (memory s) (s.reg 10#5)

structure AtCompression (l : Layout) (msg : Input l.hash l.msg) (base : Addr)
    (a s : CPU) : Prop extends Progress l msg base a s CallSite.compress.start where
  temp : s.reg 22#5 = (stack a).body + 192#64
  ready : Ready (l.keys.keys (memory a)) (stack a) (memory s)

structure AtCore (l : Layout) (msg : Input l.hash l.msg) (base : Addr)
    (a s : CPU) : Prop extends Progress l msg base a s CallSite.core.start where
  temp : s.reg 22#5 = (stack a).body + 192#64
  encoding : ∃ sum, BlsAggregateKeys.reference (l.keys.keys (memory a)) = .ok sum ∧
    BlsCoreVerify.publicKey (l.core (stack a)) (memory s) = EthLib.Cryptography.Bls.G1.compress sum
  key : ∀ sig, verdict (l.keys.keys (memory a)) l.msg sig =
    BlsCoreVerify.verdict (BlsCoreVerify.publicKey (l.core (stack a)) (memory s)) l.msg sig

structure Finished (l : Layout) (msg : Input l.hash l.msg) (base : Addr)
    (a s : CPU) : Prop extends Progress l msg base a s returnOffset where
  answer : Answer l (stack a) (memory a) (memory s)


theorem SumDone.route (h : SumDone l msg base a s)
    (r : StatusRouted s t) :
    if s.reg 10#5 = 0 then AtCompression l msg base a t else Finished l msg base a t := by
  have active : Active l msg (stack a) t := by
    exact ⟨(r.regs _).trans h.active.stack,(r.regs _).trans h.active.key,
      (r.regs _).trans h.active.message,(r.regs _).trans h.active.signature,
      (r.regs _).trans h.active.work,(r.regs _).trans h.active.output⟩
  have mem : memory t = memory s := by unfold memory; rw [r.memory]
  have trail : Trail l (stack a) (memory (start a)) (memory t) := by
    rw [mem]; exact h.trail
  split
  · rename_i ok
    refine ⟨⟨active,?_,trail⟩,?_,?_⟩
    · rw [r.pc,h.pc,rootAdvance,if_pos ok,BitVec.add_assoc]
      rfl
    · rw [r.regs]; exact h.temp
    · rw [mem]; exact h.result.ready ok
  · rename_i bad
    refine ⟨⟨active,?_,trail⟩,?_⟩
    · rw [r.pc,h.pc,rootAdvance,if_neg bad,BitVec.add_assoc]
      rfl
    · rw [mem]; exact h.result.failure bad h.zero

#print axioms SumDone.route

end Crypto.BlsFastVerify.RISCV64.Stages
