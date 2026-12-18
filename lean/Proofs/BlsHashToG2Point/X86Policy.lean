import Proofs.BlsHashToG2Point.X86Serial
import Proofs.BlsHashToG2Point.X86SwuAmbient
import Proofs.BlsHashToG2Point.X86Worker
import Proofs.ARM64.ImportedDisclosure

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

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsClearCofactor.X86_64 (cofactorStatic target scopeAt)

structure Policy (l : Layout) (base : Val) (auth : Authority) (sc : BorrowScope) : Prop where
  rights : ScopedAuthority sc auth
  mapText : ∀ (site : CallSite) (k : Fin 2) (s : Cpu),
    MapCall.Setup l k hasADX (site.target hasADX base) auth s →
    ∀ p, BlsSimpleSwu.X86_64.images hasADX (site.target hasADX base) p → sc.protected p
  clearText : ∀ k (t : Cpu), t.rip = target (CallSite.clear.target hasADX base) k →
    ∀ p, cofactorStatic (target (CallSite.clear.target hasADX base) k) t p k → sc.protected p

theorem Policy.included (p : Policy l base auth sc)
    (h : ClearCall.Setup l (CallSite.clear.target hasADX base) auth s) :
    Included (scopeAt (CallSite.clear.target hasADX base) s) sc := by
  have writes : ∀ q, (scopeAt (CallSite.clear.target hasADX base) s).exclusive q → sc.exclusive q := by
    intro q hit
    rcases h.exclusive q hit with small | buffer
    · exact p.rights.write q (h.stackWrite q small).2
    · exact p.rights.write q (h.bufferWrite q buffer).2
  refine ⟨?_,writes⟩
  intro q hit
  rcases hit with (im | ⟨k,t,pc,code⟩ | link | arg) | own
  · obtain ⟨i,eq⟩ := Crypto.ARM64.Imported.disclosure_region_offset _ _ im
    rw [eq]
    exact p.rights.exec _ (h.executeCode i.val i.isLt).2
  · exact p.clearText k t pc q code
  · exact p.rights.read q (h.readLink q link).2
  · exact p.rights.read q (h.bufferRead q (h.inside .input arg)).2
  · exact .inr (writes q own)

omit [FeatureProfile] in
theorem clipped_permissions {profile : BlsFpFromBytes64.X86_64.Profile} {k : Fin 4}
    (p : ScopedAuthority sc auth) (h : Convert.Setup l k profile auth base s) :
    ScopedAuthority sc (Convert.caller h).clipped.authority :=
  ⟨fun q r => p.read q r.1,fun q r => p.write q r.1,fun q r => p.exec q r.1⟩

#print axioms Policy.included
#print axioms clipped_permissions

end Crypto.BlsHashToG2Point.X86_64.Stages
