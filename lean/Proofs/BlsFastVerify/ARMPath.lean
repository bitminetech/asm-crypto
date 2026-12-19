import Proofs.BlsFastVerify.ARMEntry
import Proofs.BlsFastVerify.ARMBranches
import Proofs.BlsFastVerify.Child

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

open Wrapper
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] start

def returnOffset : Nat := 112

structure Progress (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a s : State) (off : Nat) : Prop where
  active : Active l msg (stack a) s
  pc : s.pc = base + BitVec.ofNat 64 off
  trail : Trail l (stack a) (memory (start a)) (memory s)

structure SumDone (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a s : State) : Prop extends Progress l msg base a s statusOffset where
  temp : s.readReg64 .x24 = (stack a).body
  zero : (memory s).read64 l.valid = 0
  result : Aggregated (l.keys.keys (memory a)) (stack a) (memory s) (s.readReg64 .x0)

structure AtCompression (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a s : State) : Prop extends Progress l msg base a s CallSite.compress.start where
  temp : s.readReg64 .x24 = (stack a).body
  ready : Ready (l.keys.keys (memory a)) (stack a) (memory s)

structure AtCore (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a s : State) : Prop extends Progress l msg base a s CallSite.core.start where
  temp : s.readReg64 .x24 = (stack a).body
  encoding : ∃ sum, BlsAggregateKeys.reference (l.keys.keys (memory a)) = .ok sum ∧
    BlsCoreVerify.publicKey (l.core (stack a)) (memory s) = EthLib.Cryptography.Bls.G1.compress sum
  key : ∀ sig, verdict (l.keys.keys (memory a)) l.msg sig =
    BlsCoreVerify.verdict (BlsCoreVerify.publicKey (l.core (stack a)) (memory s)) l.msg sig

structure Finished (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a s : State) : Prop extends Progress l msg base a s returnOffset where
  answer : Answer l (stack a) (memory a) (memory s)


def routed (base : Address) (s : State) :=
  s.setPC (base + BitVec.ofNat 64 (nextOffset (decide (s.readReg64 .x0 = 0#64))))

theorem SumDone.route (h : SumDone l msg base a s) :
    if s.readReg64 .x0 = 0#64 then AtCompression l msg base a (routed base s)
    else Finished l msg base a (routed base s) := by
  have active : Active l msg (stack a) (routed base s) :=
    ⟨h.active.stack,h.active.key,h.active.message,h.active.signature,h.active.work,h.active.output,h.active.live⟩
  split
  · rename_i ok
    refine ⟨⟨active,?_,h.trail⟩,h.temp,h.result.ready ok⟩
    simp only [routed,ok,decide_true]; rfl
  · rename_i bad
    refine ⟨⟨active,?_,h.trail⟩,h.result.failure bad h.zero⟩
    simp only [routed,decide_eq_false bad]; rfl

#print axioms SumDone.route

end Crypto.BlsFastVerify.ARM64.Stages
