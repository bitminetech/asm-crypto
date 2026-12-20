import Proofs.BlsCoreVerify.ARMKeyNative
import Proofs.BlsFastAggregateVerifyCached.ARMValidated
import Proofs.BlsFastAggregateVerifyCached.ARMChildReturn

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

open Crypto.BlsCoreVerify.ARM64.Stages (KeySite KeyRun Fixed)
open Crypto.BlsKeyValidatePoint.ARM64 (SerialResult SerialResources SamePublic outputPoint)
open Crypto.BlsHashToG2Point.ARM64.Stages (linked_retained)

def validator (base : Address) := base + BitVec.ofInt 64 CallSite.validate.delta

variable {u : State} {events : List InstructionObservation}
  (v : Space l (stack a) msg dst)
  (z : Validating l msg base fast a n i j keys c point s t)

include z in
theorem Validating.out : outputPoint t = temporary (stack a) := by
  rw [outputPoint,z.output]
  rfl

include z v in
theorem Validating.resources (site : KeySite (validator base) t) :
    SerialResources (validator base) t := by
  refine ⟨z.entry.pc,z.entry.live.trans z.resident.live,site.code,site.parser,site.subgroup,
    z.out.symm ▸ v.temp.1,?_,site.outputWrite⟩
  rw [z.out,BlsKeyValidatePoint.ARM64.stack,z.childStack]
  intro p hit
  exact Stack.child_local v.room (len := 2640) (by change 2640 ≤ 3968;decide) p
    ⟨hit.2,v.temp.2 p hit.1⟩

include z v in
theorem Validating.after (hi : l.table.reads i) (walk : KeyRun (validator base) t events u)
    (r : SerialResult t u) : Validated l msg base fast a n i j keys c point u := by
  have child : Child (stack a) (memory t) (memory u) := by
    apply Child.of_depth (len := 2640) (by change 2640 ≤ 3968;decide) v.room (linked_retained walk)
    intro p away outside
    refine r.frame p ?_ (.inr ?_)
    · rw [BlsKeyValidatePoint.ARM64.stack,z.childStack]
      exact away
    · rw [z.out];exact outside
  have data := child.preserve v z.data
  have current := z.resident.child v z.entry ⟨r.pc,r.stackRestored,r.live,r.saved⟩
    (Fixed.of_full (BlsKeyValidatePoint.ARM64.path_platform walk)) z.saved child
  refine ⟨r.pc.trans z.entry.link,current,(r.saved 11).trans (z.entry.r28.trans z.cache),
    (r.saved 10).trans (z.entry.r27.trans z.key),?_,data,?_⟩
  · rw [r.status,z.bytes]
  · intro p hp
    have found := r.output p (by rw [z.bytes,← data.table.key i hi];exact hp)
    rw [z.out] at found
    exact found

include z v in
theorem Validating.pair {x y : State} (w : Space l (stack b) msg dst)
    (other : Validating l msg base fast b n i j keys d point x y)
    (hi : l.table.reads i) (same : a.sp = b.sp)
    (left : KeySite (validator base) t) (right : KeySite (validator base) y) :
    ∃ e u f, List.length e ≤ BlsKeyValidatePoint.ARM64.instructionBound ∧
      KeyRun (validator base) t e u ∧ KeyRun (validator base) y e f ∧
      Validated l msg base fast a n i j keys c point u ∧
      Validated l msg base fast b n i j keys d point f := by
  have eq : stack a = stack b := by simp only [stack,same]
  have publicArgs : SamePublic t y := by
    refine ⟨?_,z.input.trans other.input.symm,?_,z.entry.link.trans other.entry.link.symm,
      z.bytes.trans other.bytes.symm⟩
    · rw [z.childStack,other.childStack,eq]
    · rw [z.output,other.output,eq]
  obtain ⟨u,f,e,p,q,bound,m,r⟩ := BlsKeyValidatePoint.ARM64.paired_serial
    (z.resources v left) (other.resources w right) publicArgs
  exact ⟨e,u,f,bound,p,q,z.after v hi p m,other.after w hi q r⟩

#print axioms Validating.out
#print axioms Validating.resources
#print axioms Validating.after
#print axioms Validating.pair

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
