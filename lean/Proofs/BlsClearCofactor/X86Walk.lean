import Proofs.BlsClearCofactor.X86PsiSchedule
import Proofs.BlsClearCofactor.X86Psi2Schedule
import Proofs.BlsClearCofactor.X86ADXPsiSchedule
import Proofs.BlsClearCofactor.X86ADXPsi2Schedule
import Proofs.BlsG2MulNegX.X86Equal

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

inductive Serial (base : Val) (auth : Authority) :
    Cpu → Trace → Cpu → Prop where
  | wrapper {s e t} (run : LinkedReplay (family base) auth s e t) :
      Serial base auth s e t
  | signed {origin s e t} (pc : origin.rip = target base .signed)
      (run : BlsG2MulNegX.X86_64.Path origin auth s e t) :
      Serial base auth s e t
  | add {origin s e t} (pc : origin.rip = target base .add)
      (run : BlsG2Add.X86_64.Path origin auth s e t) :
      Serial base auth s e t
  | double {origin s e t} (pc : origin.rip = target base .double)
      (run : BlsG2Double.X86_64.Path origin auth s e t) :
      Serial base auth s e t
  | neg {s e t} (run : BlsG2Neg.X86_64.LinkedReplay (target base .neg) auth s e t) :
      Serial base auth s e t
  | psi {s e t} (mode : hasADX = false)
      (run : BlsPsi.X86_64.AmbientNative (target base .psi) auth s e t) :
      Serial base auth s e t
  | psiADX {s e t} (mode : hasADX = true)
      (run : BlsPsi.X86_64.ADX.AmbientNative (target base .psi) auth s e t) :
      Serial base auth s e t
  | psi2 {s e t} (mode : hasADX = false)
      (run : BlsPsi2.X86_64.Native (target base .psi2) auth s e t) :
      Serial base auth s e t
  | psi2ADX {s e t} (mode : hasADX = true)
      (run : BlsPsi2.X86_64.ADX.Native (target base .psi2) auth s e t) :
      Serial base auth s e t
  | append {s e t f u} (head : Serial base auth s e t)
      (tail : Serial base auth t f u) : Serial base auth s (e ++ f) u

inductive Scheduled (base : Val) (auth : Authority) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → Trace → Cpu → Prop where
  | wrapper {tick s e t} (run : LinkedSchedule (family base) auth env tick s e t) :
      Scheduled base auth env tick s e t
  | signed {origin tick s e t} (pc : origin.rip = target base .signed)
      (run : BlsG2MulNegX.X86_64.ScheduledPath origin auth env tick s e t) :
      Scheduled base auth env tick s e t
  | add {origin tick s e t} (pc : origin.rip = target base .add)
      (run : BlsG2Add.X86_64.ScheduledPath origin auth env tick s e t) :
      Scheduled base auth env tick s e t
  | double {origin tick s e t} (pc : origin.rip = target base .double)
      (run : BlsG2Double.X86_64.ScheduledPath origin auth env tick s e t) :
      Scheduled base auth env tick s e t
  | neg {tick s e t} (run : BlsG2Neg.X86_64.LinkedSchedule (target base .neg) auth env tick s e t) :
      Scheduled base auth env tick s e t
  | psi {tick s e t} (mode : hasADX = false)
      (run : BlsPsi.X86_64.AmbientSchedule (target base .psi) auth env tick s e t) :
      Scheduled base auth env tick s e t
  | psiADX {tick s e t} (mode : hasADX = true)
      (run : BlsPsi.X86_64.ADX.AmbientSchedule (target base .psi) auth env tick s e t) :
      Scheduled base auth env tick s e t
  | psi2 {tick s e t} (mode : hasADX = false)
      (run : BlsPsi2.X86_64.AmbientSchedule (target base .psi2) auth env tick s e t) :
      Scheduled base auth env tick s e t
  | psi2ADX {tick s e t} (mode : hasADX = true)
      (run : BlsPsi2.X86_64.ADX.AmbientSchedule (target base .psi2) auth env tick s e t) :
      Scheduled base auth env tick s e t
  | append {tick s e t f u} (head : Scheduled base auth env tick s e t)
      (tail : Scheduled base auth env (tick+e.length) t f u) : Scheduled base auth env tick s (e ++ f) u

structure Walk (base : Val) (auth : Authority) (wide : BorrowScope) (s : Cpu) (e : Trace) (t : Cpu) : Prop where
  serial : Serial base auth s e t
  platform : platformState t = platformState s
  rights : Permits wide e
  ambient : ∀ {outer : BorrowScope}, Included wide outer → ∀ (env : Environment outer)
    (tick : Nat) (m : Mem), KeepsBorrowed outer s.mem.read m.read →
    ∃ out, Scheduled base auth env tick {s with mem := m} e {t with mem := out} ∧
      KeepsBorrowed outer t.mem.read out.read

theorem Walk.schedule (p : Walk base a wide s e t) (env : Environment wide)
    (tick : Nat) (m : Mem) (h : KeepsBorrowed wide s.mem.read m.read) :
    ∃ out, Scheduled base a env tick {s with mem := m} e {t with mem := out} ∧
      KeepsBorrowed wide t.mem.read out.read :=
  p.ambient ⟨fun _ ok => ok,fun _ ok => ok⟩ env tick m h

omit [FeatureProfile] in
theorem Included.trans {first second third : BorrowScope} (x : Included first second)
    (y : Included second third) : Included first third :=
  ⟨fun p h => y.held p (x.held p h),fun p h => y.owned p (x.owned p h)⟩

theorem Walk.append (x : Walk base a wide s e t) (y : Walk base a wide t f u) :
    Walk base a wide s (e ++ f) u := by
  refine ⟨.append x.serial y.serial,y.platform.trans x.platform,?_,?_⟩
  · intro row hr
    exact (List.mem_append.mp hr).elim (x.rights row) (y.rights row)
  · intro outer inc env tick m same
    obtain ⟨n,p,h⟩ := x.ambient inc env tick m same
    obtain ⟨o,q,z⟩ := y.ambient inc env (tick+e.length) n h
    exact ⟨o,.append p q,z⟩

theorem Walk.wrapper (sub : Subset b a) (rights : ScopedAuthority wide b)
    (held : ∀ j < byteLength instructions, wide.protected (base+BitVec.ofNat 64 j))
    (run : LinkedReplay (family base) b s e t) :
    Walk base a wide s e t := by
  refine ⟨.wrapper (BlsG2Double.X86_64.weaken_replay sub run),run.keeps_platform,
    run.borrowed_accesses rights,?_⟩
  intro outer inc env tick m same
  obtain ⟨n,p,h⟩ := run.scheduled env (inc.rights rights)
    (by rintro ⟨⟩ i hi;exact inc.held _ (held i hi)) tick m same
  exact ⟨n,.wrapper (BlsG2Double.X86_64.weaken_schedule sub p),h⟩

#print axioms Walk.schedule
#print axioms Included.trans
#print axioms Walk.append
#print axioms Walk.wrapper

end Crypto.BlsClearCofactor.X86_64
