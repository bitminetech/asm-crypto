import Proofs.BlsG2Mul.X86StandardOriginal
import Proofs.BlsG2Double.X86Equal

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5600000

namespace Crypto.BlsG2Mul.Standard.X86_64
variable [BlsG2Double.X86_64.FeatureProfile]
open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.BlsFp6Mul.X86_64 (Subset)

private theorem double_transport {a b : Authority} (rights : Subset a b)
    {start anchor s t : Cpu} (same : start.rip = anchor.rip) {events : List Event}
    (path : BlsG2Double.X86_64.Path start a s events t) : BlsG2Double.X86_64.Path anchor b s events t := by
  induction path with
  | nil => exact .nil _
  | localSegment front _ ih =>
    exact .localSegment (same ▸ BlsG2Double.X86_64.weaken_replay rights front) ih
  | multiply located front _ ih =>
    exact .multiply (by simpa only [BlsG2Double.X86_64.anchor,same] using located) (BlsG2Double.X86_64.weaken_replay rights front) ih
  | addition located front _ ih =>
    exact .addition (by simpa only [BlsG2Double.X86_64.anchor,same] using located) (BlsG2Double.X86_64.weaken_replay rights front) ih
  | subtract located front _ ih =>
    exact .subtract (by simpa only [BlsG2Double.X86_64.anchor,same] using located) (BlsG2Double.X86_64.weaken_replay rights front) ih
  | square located front _ ih =>
    exact .square (by simpa only [BlsG2Double.X86_64.anchor,same] using located) (BlsG2Double.X86_64.weaken_replay rights front) ih


private theorem add_transport {a b : Authority} (rights : Subset a b)
    {start anchor s t : Cpu} (same : start.rip = anchor.rip) {events : List Event}
    (path : BlsG2Add.X86_64.Path start a s events t) : BlsG2Add.X86_64.Path anchor b s events t := by
  induction path with
  | nil => exact .nil _
  | localSegment front _ ih =>
    exact .localSegment (same ▸ BlsG2Double.X86_64.weaken_replay rights front) ih
  | childSegment front _ ih =>
    exact .childSegment (double_transport rights (by simp only [BlsG2Add.X86_64.doubleAnchor,same]) front) ih

variable {base : Val} {c : Invocation base}

abbrev addRoute (a : BlsG2Add.X86_64.Resources (addBase base)) (t : Cpu) (e : List Event) :=
  BlsG2Add.X86_64.CallRoute (BlsG2Add.X86_64.clip a) t e

theorem add_path (a : BlsG2Add.X86_64.Resources (addBase base)) (auth : a.authority = c.authority) :
    ∃ t e, Path c.cpu c.authority a.cpu e t ∧ addRoute (base := base) a t e ∧
      BlsG2Add.X86_64.CallResult (BlsG2Add.X86_64.clip a) t := by
  obtain ⟨t,e,run,route,effect⟩ := BlsG2Add.X86_64.native_call (BlsG2Add.X86_64.clip a)
  have rights := BlsG2Add.X86_64.clip_subset a
  rw [auth] at rights
  have pc : a.cpu.rip = (addAnchor c.cpu).rip := by
    rw [a.pc]
    simp only [addAnchor,addAnchor,BlsG2Add.X86_64.doubleAnchor,c.pc,double_location]
  refine ⟨t,e,Path.nestedRun ?_,route,effect⟩
  exact add_transport rights pc run

abbrev doubleRoute (a : BlsG2Double.X86_64.Resources (doubleBase base)) (t : Cpu) (e : List Event) :=
  BlsG2Double.X86_64.Transcript (BlsG2Double.X86_64.clip a) t e

theorem double_path (a : BlsG2Double.X86_64.Resources (doubleBase base)) (auth : a.authority = c.authority) :
    ∃ t e, Path c.cpu c.authority a.cpu e t ∧ doubleRoute (base := base) a t e ∧
      BlsG2Double.X86_64.SerialResult (BlsG2Double.X86_64.clip a) t := by
  obtain ⟨t,e,run,route,effect⟩ := BlsG2Double.X86_64.serial (BlsG2Double.X86_64.clip a)
  have rights := BlsG2Double.X86_64.clip_subset a
  rw [auth] at rights
  have pc : a.cpu.rip = (doubleAnchor c.cpu).rip := by
    rw [a.pc]
    simp only [doubleAnchor,addAnchor,BlsG2Add.X86_64.doubleAnchor,c.pc,double_location]
  refine ⟨t,e,Path.nestedRun ?_,route,effect⟩
  simpa only [List.append_nil] using BlsG2Add.X86_64.Path.childSegment (start := addAnchor c.cpu)
    (double_transport rights (anchor := doubleAnchor c.cpu) pc run) (.nil _)

#print axioms add_path
#print axioms double_path
end Crypto.BlsG2Mul.Standard.X86_64
