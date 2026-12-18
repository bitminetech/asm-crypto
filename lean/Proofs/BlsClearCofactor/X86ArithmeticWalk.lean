import Proofs.BlsClearCofactor.X86Walk

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

namespace Crypto.BlsClearCofactor.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG2Mul.Standard.X86_64 (parentTrace callAt called)
open Crypto.BlsClearCofactorImage
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (DataGrants CodeAuthority)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)


open Crypto.X86_64 (Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.BlsG2Double.X86_64 (hasADX)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.BlsG2Double (pointRegion pointValue readPoint decode)
open Crypto.BlsG2Mul (Canonical Holds)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Keccak256 (byteLength)
variable [FeatureProfile]
variable {base : Val} {a b : Authority} {s t u : Cpu} {e f : Trace} {wide : BorrowScope}

theorem signed_walk (c : BlsG2MulNegX.X86_64.Resources (target base .signed))
    (incl : Included (BlsG2MulNegX.X86_64.scopeAt (target base .signed) c.cpu) wide)
    (path : BlsG2MulNegX.X86_64.Path c.cpu (BlsG2MulNegX.X86_64.clip c).authority c.cpu e t) :
    Walk base c.authority wide c.cpu e t := by
  have sub := BlsG2MulNegX.X86_64.clip_subset c
  let d := BlsG2MulNegX.X86_64.clip c
  have rights := incl.rights d.scopeAuthority
  have held : BlsG2MulNegX.X86_64.ImageBorrow c.cpu wide :=
    ⟨fun i j fit => incl.held _ ((BlsG2MulNegX.X86_64.all_code_held d).code i j fit)⟩
  refine ⟨.signed (origin := c.cpu) c.pc (BlsG2MulNegX.X86_64.Path.weaken sub path),
    path.platform,path.rights rights,?_⟩
  intro outer inc env tick m same
  obtain ⟨n,p,h⟩ := path.scheduled env (inc.rights rights)
    ⟨fun i j hj => inc.held _ (held.code i j hj)⟩ tick m same
  exact ⟨n,.signed (origin := c.cpu) c.pc (BlsG2MulNegX.X86_64.ScheduledPath.weaken sub p),h⟩

theorem add_walk (c : BlsG2Add.X86_64.Resources (target base .add))
    (incl : Included (BlsG2Add.X86_64.scopeAt (target base .add) c.cpu) wide)
    (path : BlsG2Add.X86_64.Path c.cpu (BlsG2Add.X86_64.clip c).authority c.cpu e t) :
    Walk base c.authority wide c.cpu e t := by
  have sub := BlsG2Add.X86_64.clip_subset c
  let d := BlsG2Add.X86_64.clip c
  have rights := incl.rights d.scopeAuthority
  have held : BlsG2Add.X86_64.ImageBorrow c.cpu wide :=
    ⟨fun i j fit => incl.held _ ((BlsG2Add.X86_64.all_code_held d).code i j fit)⟩
  refine ⟨.add (origin := c.cpu) c.pc (BlsG2Add.X86_64.Path.weaken sub path),
    path.platform,path.rights rights,?_⟩
  intro outer inc env tick m same
  obtain ⟨n,p,h⟩ := path.scheduled env (inc.rights rights)
    ⟨fun i j hj => inc.held _ (held.code i j hj)⟩ tick m same
  exact ⟨n,.add (origin := c.cpu) c.pc (BlsG2Add.X86_64.ScheduledPath.weaken sub p),h⟩

theorem double_walk (c : BlsG2Double.X86_64.Resources (target base .double))
    (incl : Included (BlsG2Double.X86_64.scopeAt (target base .double) c.cpu) wide)
    (path : BlsG2Double.X86_64.Path c.cpu (BlsG2Double.X86_64.clip c).authority c.cpu e t) :
    Walk base c.authority wide c.cpu e t := by
  have sub := BlsG2Double.X86_64.clip_subset c
  let d := BlsG2Double.X86_64.clip c
  have rights := incl.rights d.scopeAuthority
  have held : BlsG2Double.X86_64.ImageBorrow c.cpu wide :=
    ⟨fun i j fit => incl.held _ ((BlsG2Double.X86_64.all_code_held d).code i j fit)⟩
  refine ⟨.double (origin := c.cpu) c.pc (BlsG2Double.X86_64.Path.weaken sub path),
    path.platform,path.rights rights,?_⟩
  intro outer inc env tick m same
  obtain ⟨n,p,h⟩ := path.scheduled env (inc.rights rights)
    ⟨fun i j hj => inc.held _ (held.code i j hj)⟩ tick m same
  exact ⟨n,.double (origin := c.cpu) c.pc (BlsG2Double.X86_64.ScheduledPath.weaken sub p),h⟩

open Crypto.BlsFp6Mul.X86_64 (permits_weaken)
omit [FeatureProfile] in
private theorem neg_transport {a b : Authority} (rights : Subset a b)
    {base : Val} {s t : Cpu} {events : List Event}
    (path : BlsG2Neg.X86_64.LinkedReplay base a s events t) :
    BlsG2Neg.X86_64.LinkedReplay base b s events t := by
  induction path with
  | nil => exact .nil _
  | step live fetched form seen access _ ih => exact .step live fetched form seen (permits_weaken rights access) ih

omit [FeatureProfile] in
private theorem weaken_neg_scheduled {a b : Authority} (h : Subset a b) {base : Val}
    {s t : Cpu} {events : List Event} {scope : BorrowScope} {env : Environment scope} {tick : Nat}
    (p : BlsG2Neg.X86_64.LinkedSchedule base a env tick s events t) :
    BlsG2Neg.X86_64.LinkedSchedule base b env tick s events t := by
  induction p with
  | nil => exact .nil _ _
  | step live fetched form seen access _ ih => exact .step live fetched form seen (permits_weaken h access) ih

theorem neg_walk (c : BlsG2Neg.X86_64.Invocation (target base .neg))
    (incl : Included (BlsG2Neg.X86_64.scope (target base .neg) c.cpu) wide)
    (path : BlsG2Neg.X86_64.LinkedReplay (target base .neg) c.authority c.cpu e t) :
    Walk base c.callerAuthority wide c.cpu e t := by
  have sub : Subset c.authority c.callerAuthority := ⟨fun _ h => h.1,fun _ h => h.1,fun _ h => h.1⟩
  have rights := incl.rights c.permissions
  refine ⟨.neg (neg_transport sub path),path.keeps_platform,path.borrowed_accesses rights,?_⟩
  intro outer inc env tick m same
  obtain ⟨n,p,h⟩ := path.scheduled env (inc.rights rights)
    (fun i j fit => (incl.trans inc).held _ (c.codeHeld i j fit)) tick m same
  exact ⟨n,.neg (weaken_neg_scheduled sub p),h⟩

#print axioms signed_walk
#print axioms add_walk
#print axioms double_walk
#print axioms neg_walk

end Crypto.BlsClearCofactor.X86_64
