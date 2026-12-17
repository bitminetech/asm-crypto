import Proofs.KzgComputeKzgProof.ARMOpeningScheduled
import Proofs.KzgComputeKzgProof.ARMBridge

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ComputeKzgProof.ARM64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open EthLib.Cryptography.Kzg (TrustedSetup)
open Arm64 (State)

variable {rom : Region → Prop} {base : Word} {s u v : State} {size : Nat} {c : Invocation rom base s size}

variable {st : TrustedSetup}

structure OpeningRun (e : Opening c st u) (env : Environment rom base s size) (tick : Nat) (es : Trace) (v : State) : Prop where
  path : Crypto.ARM64.Linked.LinkedSchedule (Crypto.Kzg.ProofImpl.ARM64.imageAt (openingBase base)) (e.context env tick) 0 u es v
  result : Crypto.Kzg.ProofImpl.ARM64.ScheduledResult (e.caller) v
  allowed : Allowed rom base s size es
  idle : Idle c v
  resume : Resume s u v
  pc : v.pc = u.readReg64 .lr
  outputs : OutputSame c u → OutputSame c v
  value : Computed (buffers s size) st (source s) (inputZ s) v.mem

theorem opening_adapt (e : Opening c st u) (env : Environment rom base s size) (tick : Nat) (es : Trace) (v : State)
    (path : Crypto.ARM64.Linked.LinkedSchedule (Crypto.Kzg.ProofImpl.ARM64.imageAt (openingBase base)) (e.context env tick) 0 u es v) (result : Crypto.Kzg.ProofImpl.ARM64.ScheduledResult (e.caller) v)
    (access : ∀ i ∈ es, Crypto.Baseline.CallAccess (openingScope c u) (Crypto.ARM64.Imported.observedAccessEvent i)) :
    OpeningRun e env tick es v := by
  have keep (p : Address) (hp : (scope rom base s size).protected p)
      (off : ¬openingOwned u p) : v.mem.cells p = u.mem.cells p :=
    result.frame p (opening_covers c u p hp) (fun w => off (.inl w)) (fun w => off (.inr w))
  have intact : Intact c v := by
    constructor
    · intro p hit
      exact (keep p (.inl hit) (fun w => c.mapping.apart p hit (e.route.exclusive p w))).trans
        (e.before.shared p hit)
    · intro p hit
      have inside := saves_inside c p hit
      have stk := c.local_inside p inside
      refine (keep p (.inr (.inl stk)) ?_).trans (e.before.saved p hit)
      rintro (stack|work)
      · exact opening_separate e.call p ⟨stack,inside⟩
      · rw [opening_request e.args] at work
        exact c.mapping.stackStorage p ⟨stk,e.call.ready.opening_writes p work⟩
  have idle : Idle c v := by
    have same (p : Address) (hit : (scope rom base s size).protected p) : v.mem.perm p = u.mem.perm p :=
      Crypto.Kzg.ComputeCells.ARM64.linked_permissions path
        (Crypto.Kzg.ComputeCells.ARM64.nested_holds env tick e.route hit)
    refine ⟨intact,?_,?_⟩
    · intro p hit
      exact Crypto.Kzg.ComputeCells.ARM64.linked_readable path
        (Crypto.Kzg.ComputeCells.ARM64.nested_holds env tick e.route hit) (e.call.read p hit)
    · intro p hit
      simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,same p (.inr hit)] using e.call.write p hit
  have updates : OutputSame c u → OutputSame c v := by
    intro old p hit
    have held : (scope rom base s size).protected p := .inr (.inr (.inr hit))
    refine (keep p held ?_).trans (old p hit)
    rintro (stack|work)
    · have st := opening_inside e.call p stack
      exact hit.elim (fun out => c.mapping.stackOutput p ⟨st,out⟩)
        (fun ans => c.mapping.stackAnswer p ⟨st,ans⟩)
    · rw [opening_request e.args] at work
      have wr := e.call.ready.opening_writes p work
      exact hit.elim (fun out => e.call.ready.outputScratch p ⟨out,wr⟩)
        (fun ans => e.call.ready.answerScratch p ⟨ans,wr⟩)
  have value : (Crypto.Kzg.ProofImpl.ARM64.request u).Result st u.mem v.mem := result.output
  rw [opening_request e.args] at value
  have succeeded := computed e.call.ready e.parsed e.scalar value
  refine ⟨path,result,fun i hi => e.route.widen (access i hi),idle,?_,result.pc,updates,succeeded⟩
  exact ⟨result.stackRestored.trans e.call.stack,result.live,result.platform.2.2.2,
    result.platform.2.1,result.platform.2.2.1,result.platform.1⟩

#print axioms opening_adapt

end Crypto.Kzg.ComputeKzgProof.ARM64
