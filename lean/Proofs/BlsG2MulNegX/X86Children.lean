import Proofs.BlsG2MulNegX.X86Resources

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 17000
namespace Crypto.BlsG2MulNegX.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)
variable [BlsG2Double.X86_64.FeatureProfile]

private theorem mul_transport {a b : Authority} (rights : Subset a b)
    {start anchor s t : Cpu} (same : start.rip = anchor.rip) {events : List Event}
    (path : BlsG2Mul.Standard.X86_64.Path start a s events t) :
    BlsG2Mul.Standard.X86_64.Path anchor b s events t := by
  induction path with
  | nil => exact .nil _
  | localSegment front _ ih =>
    exact .localSegment (same ▸ BlsG2Double.X86_64.weaken_replay rights front) ih
  | childSegment front _ ih =>
    exact .childSegment (BlsG2Mul.Standard.X86_64.add_transport rights
      (by simp only [BlsG2Mul.Standard.X86_64.addAnchor,same]) front) ih

private theorem neg_transport {a b : Authority} (rights : Subset a b)
    {base : Val} {s t : Cpu} {events : List Event}
    (path : BlsG2Neg.X86_64.LinkedReplay base a s events t) :
    BlsG2Neg.X86_64.LinkedReplay base b s events t := by
  induction path with
  | nil => exact .nil _
  | step live fetched form seen access _ ih => exact .step live fetched form seen (permits_weaken rights access) ih

variable {base : Val} {c : Invocation base}

abbrev mulRoute (a : BlsG2Mul.Standard.X86_64.Resources (mulBase base)) (t : Cpu) (e : List Event) :=
  BlsG2Mul.Standard.X86_64.CallRoute (BlsG2Mul.Standard.X86_64.clip a) t e

theorem mul_path (a : BlsG2Mul.Standard.X86_64.Resources (mulBase base)) (auth : a.authority = c.authority) :
    ∃ t e, Path c.cpu c.authority a.cpu e t ∧ mulRoute (base := base) a t e ∧
      BlsG2Mul.Standard.X86_64.CallResult (BlsG2Mul.Standard.X86_64.clip a) t := by
  obtain ⟨t,e,run,route,effect⟩ := BlsG2Mul.Standard.X86_64.native_call (BlsG2Mul.Standard.X86_64.clip a)
  have rights := BlsG2Mul.Standard.X86_64.clip_subset a
  rw [auth] at rights
  have pc : a.cpu.rip = (mulAnchor c.cpu).rip := by simp only [a.pc,mulAnchor,c.pc]
  exact ⟨t,e,Path.nestedRun (mul_transport rights pc run),route,effect⟩

open Crypto.BlsG2Neg.X86_64 (prepare_call ready_call fp2_returned finish native_path native_result callEvent)

def negRoute (a : BlsG2Neg.X86_64.Invocation (negBase base)) (e : List Event) :=
  ∃ x y z, BlsG2Neg.X86_64.Path a x y z ∧ e = x ++ [callEvent a.cpu] ++ y ++ z

theorem neg_path (a : BlsG2Neg.X86_64.Invocation (negBase base)) (auth : a.callerAuthority = c.authority) :
    ∃ t e, Path c.cpu c.authority a.cpu e t ∧ negRoute (base := base) a e ∧
      BlsG2Neg.X86_64.Result a t ∧ ∀ p, ¬(BlsG2Neg.X86_64.scope (negBase base) a.cpu).exclusive p →
        t.mem.read p = a.cpu.mem.read p := by
  have initial := prepare_call a
  have ready := ready_call a initial
  have negated := fp2_returned a ready
  have final := finish a initial ready negated
  obtain ⟨x,y,z,path⟩ := native_path a initial ready negated final
  have result := native_result a initial ready negated final path.actual.keeps_platform
  have rights : Subset a.authority a.callerAuthority := ⟨fun _ h => h.1,fun _ h => h.1,fun _ h => h.1⟩
  rw [auth] at rights
  have walk := neg_transport rights path.actual
  refine ⟨_,_,?_,⟨x,y,z,path,rfl⟩,result,fun p h => path.actual.keeps_unwritable p (fun w => h w.2)⟩
  apply Path.negRun
  rw [c.pc]
  exact walk

#print axioms mul_path
#print axioms neg_path
end Crypto.BlsG2MulNegX.X86_64
