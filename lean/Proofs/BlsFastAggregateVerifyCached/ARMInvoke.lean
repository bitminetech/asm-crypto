import Proofs.BlsFastAggregateVerifyCached.ARMHitPair
import Proofs.BlsFastAggregateVerifyCached.ARMEntered
import Proofs.BlsFastAggregateVerifyCached.Answer
import Proofs.BlsFastAggregateVerifyCached.Protection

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

abbrev CallAccess := CompareAccess
variable (h : CallAccess l msg dst base a)
def calling (_base : Address) (site : CallSite) (s : State) := entered site s

include h in
theorem CallAccess.pair (q : CallAccess l msg dst base b)
    (site : CallSite)
    (lhs : Effect l (stack a) (memory a) (memory s))
    (rhs : Effect l (stack b) (memory b) (memory t))
    (ps : s.pc = base+BitVec.ofNat 64 site.start)
    (pt : t.pc = base+BitVec.ofNat 64 site.start)
    (ls : s.status = .Running) (lt : t.status = .Running)
    (stackS : s.sp = (stack a).body) (stackT : t.sp = (stack b).body)
    (same : a.sp = b.sp)
    : ∃ e, List.length e = site.arguments.length + 1 ∧
        LinkedExecution (imageAt base) s e (calling base site s) ∧
        LinkedExecution (imageAt base) t e (calling base site t) := by
  have is := h.entry.image s lhs
  have it := q.entry.image t rhs
  have sameSP : s.sp = t.sp := by
    rw [stackS,stackT]
    simp only [BlsMillerLoop.Stack.body,stack,same]
  refine ⟨_,?_,invoke_segment site ps is ls,?_⟩
  · rw [invoke_events_length]
    cases site <;> decide
  · rw [sameSP]
    exact invoke_segment site pt it lt

#print axioms CallAccess.pair

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
