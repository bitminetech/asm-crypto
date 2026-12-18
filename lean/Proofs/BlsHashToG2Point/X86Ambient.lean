import Proofs.BlsHashToG2Point.X86Schedule

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Stages

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte platformState Environment byteView ReportedAccess)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Included Permits)
open Crypto.BlsXmd.X86_64 (Context)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.Keccak256 (byteLength)
variable [FeatureProfile]
variable {base top : Val} {auth : Authority} {l : Layout} {sc : BorrowScope} {c : Context}
  {s t u v a : Cpu} {e f : List Event} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst}
attribute [local instance] isoProfile

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpFromBytes64.X86_64 (Image)

theorem Route.realize {k : CallSite}
    (r : Route l (k.target hasADX base) auth s e t) (p : Policy l base auth sc) :
    Realized base c auth sc s e t := by
  cases r with
  | convert h r =>
    have perm := clipped_permissions p.rights h
    refine ⟨r.path.borrowed_accesses perm,?_⟩
    intro env tick m same
    have code (i : BlsFpFromBytes64.X86_64.Image) (j : Nat) (fit : j < byteLength (i.bytes fieldProfile)) :
        sc.protected (i.address (k.target hasADX base) + BitVec.ofNat 64 j) :=
      p.rights.exec _ (h.imageRights i _ (caller_region_contains_offset _ (h.codeValid i) _ fit)).2
    obtain ⟨out,run,held⟩ := r.path.scheduled env perm code tick m same
    have sub : BlsFp6Mul.X86_64.Subset (Convert.caller h).clipped.authority auth :=
      ⟨fun _ h => h.1,fun _ h => h.1,fun _ h => h.1⟩
    exact ⟨out,.field k (BlsG2Double.X86_64.weaken_schedule sub run),held⟩
  | map h r =>
    refine ⟨r.path.borrowed p.rights,?_⟩
    intro env tick m same
    obtain ⟨out,run,held⟩ := swu_ambient r.path (p.mapText k _ _ h) env p.rights tick m same
    exact ⟨out,.map k run,held⟩
  | iso h r =>
    refine ⟨r.path.rights p.rights,?_⟩
    intro env tick m same
    have code : BlsIsoMapG2.X86_64.ImageBorrow s sc :=
      ⟨fun i j fit => p.rights.exec _ (h.executeCode i j fit).2⟩
    obtain ⟨out,run,held⟩ := r.path.scheduled env p.rights code tick m same
    exact ⟨out,.iso k s h.pc run,held⟩
  | add h r =>
    refine ⟨r.path.rights p.rights,?_⟩
    intro env tick m same
    have code : BlsG2Add.X86_64.ImageBorrow s sc :=
      ⟨fun i j fit => p.rights.exec _ (h.executeCode i j fit).2⟩
    obtain ⟨out,run,held⟩ := r.path.scheduled env p.rights code tick m same
    exact ⟨out,.add k s h.pc run,held⟩

theorem Path.realize (h : Path l base top auth s e t) (p : Policy l base auth sc) :
    Realized base c auth sc s e t := by
  induction h with
  | wrapper ready run =>
    refine ⟨run.borrowed_accesses p.rights,?_⟩
    intro env tick m same
    obtain ⟨out,path,held⟩ := run.scheduled env p.rights
      (fun _ j hj => p.rights.exec _ (ready.code.code j hj).2) tick m same
    exact ⟨out,.wrapper path,held⟩
  | append _ _ x y => exact x.append y
  | @child a i start log last active entry run =>
    cases run with
    | early r => exact r.realize p
    | clear eq h r =>
      subst i
      have inc := p.included h
      have walk := r.complete.path
      refine ⟨inc.permissions walk.rights,?_⟩
      intro env tick m same
      obtain ⟨out,path,held⟩ := walk.ambient inc env tick m same
      exact ⟨out,.clear path,held⟩

#print axioms Route.realize
#print axioms Path.realize

end Crypto.BlsHashToG2Point.X86_64.Stages
