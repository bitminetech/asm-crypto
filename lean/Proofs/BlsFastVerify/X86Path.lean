import Proofs.BlsFastVerify.X86Entry
import Proofs.BlsFastVerify.X86Branches
import Proofs.BlsFastVerify.Child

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

open Wrapper
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] start

def returnOffset : Nat := 97

structure Progress (l : Layout) (msg : Input l.hash l.msg) (base : Val)
    (a s : Cpu) (off : Nat) : Prop where
  active : Active l msg (stack a) s
  pc : s.rip = base + BitVec.ofNat 64 off
  trail : Trail l (stack a) (memory (start a)) (memory s)

structure SumDone (l : Layout) (msg : Input l.hash l.msg) (base : Val)
    (a s : Cpu) : Prop extends Progress l msg base a s statusOffset where
  temp : s.regs.get .r15 = (stack a).body
  zero : (memory s).read64 l.valid = 0
  result : Aggregated (l.keys.keys (memory a)) (stack a) (memory s) (s.regs.get .rax)

structure AtCompression (l : Layout) (msg : Input l.hash l.msg) (base : Val)
    (a s : Cpu) : Prop extends Progress l msg base a s CallSite.compress.start where
  temp : s.regs.get .r15 = (stack a).body
  ready : Ready (l.keys.keys (memory a)) (stack a) (memory s)

structure AtCore (l : Layout) (msg : Input l.hash l.msg) (base : Val)
    (a s : Cpu) : Prop extends Progress l msg base a s CallSite.core.start where
  temp : s.regs.get .r15 = (stack a).body
  encoding : ∃ sum, BlsAggregateKeys.reference (l.keys.keys (memory a)) = .ok sum ∧
    BlsCoreVerify.publicKey (l.core (stack a)) (memory s) = EthLib.Cryptography.Bls.G1.compress sum
  key : ∀ sig, verdict (l.keys.keys (memory a)) l.msg sig =
    BlsCoreVerify.verdict (BlsCoreVerify.publicKey (l.core (stack a)) (memory s)) l.msg sig

structure Finished (l : Layout) (msg : Input l.hash l.msg) (base : Val)
    (a s : Cpu) : Prop extends Progress l msg base a s returnOffset where
  answer : Answer l (stack a) (memory a) (memory s)


theorem SumDone.route (h : SumDone l msg base a s)
    (r : Routed s t) :
    if s.regs.get .rax = 0 then AtCompression l msg base a t else Finished l msg base a t := by
  have active : Active l msg (stack a) t := by
    refine ⟨?_,?_,?_,?_,?_,?_,r.live⟩ <;> rw [r.registers]
    · exact h.active.stack
    · exact h.active.key
    · exact h.active.message
    · exact h.active.signature
    · exact h.active.work
    · exact h.active.output
  have mem : memory t = memory s := by unfold memory; rw [r.memory]
  have trail : Trail l (stack a) (memory (start a)) (memory t) := by
    rw [mem]; exact h.trail
  split
  · rename_i ok
    refine ⟨⟨active,?_,trail⟩,?_,?_⟩
    · rw [r.pc,h.pc,rootAdvance,if_pos ok,BitVec.add_assoc]
      rfl
    · rw [r.registers]; exact h.temp
    · rw [mem]; exact h.result.ready ok
  · rename_i bad
    refine ⟨⟨active,?_,trail⟩,?_⟩
    · rw [r.pc,h.pc,rootAdvance,if_neg bad,BitVec.add_assoc]
      rfl
    · rw [mem]; exact h.result.failure bad h.zero

#print axioms SumDone.route

end Crypto.BlsFastVerify.X86_64.Stages
