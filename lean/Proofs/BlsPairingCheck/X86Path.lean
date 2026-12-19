import Proofs.BlsPairingCheck.X86Register
import Proofs.BlsPairingCheck.X86Embed
import Proofs.BlsG1Affine.X86Schedule
import Proofs.BlsG2Affine.X86Schedule
import Proofs.BlsMillerLoop.X86Path
import Proofs.BlsFp12Conjugate.X86Linked
import Proofs.BlsFp12MulStandard.X86Schedule
import Proofs.BlsFinalExponentiation.X86Path

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86 Crypto.Baseline
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

variable [FeatureProfile]

structure ImageBorrow (start : Cpu) (scope : BorrowScope) : Prop where
  code : ∀ (i : Piece) (j : Nat), j < byteLength (i.bytes start) →
    scope.protected (i.addr start + BitVec.ofNat 64 j)

theorem ImageBorrow.g1 {start t : Cpu} {scope : BorrowScope}
    (h : ImageBorrow start scope) (pc : t.rip = g1Base start.rip) :
    BlsG1Affine.X86_64.ImageBorrow t scope := by
  constructor
  intro i j fit
  rw [g1_address pc]
  exact h.code (.g1 i) j fit

theorem ImageBorrow.g2 {start t : Cpu} {scope : BorrowScope}
    (h : ImageBorrow start scope) (pc : t.rip = g2Base start.rip) :
    BlsG2Affine.X86_64.ImageBorrow t scope := by
  constructor
  intro i j fit
  rw [g2_address pc]
  exact h.code (.g2 i) j fit

theorem ImageBorrow.miller {start t : Cpu} {scope : BorrowScope}
    (h : ImageBorrow start scope) (pc : t.rip = millerBase start.rip) :
    BlsMillerLoop.X86_64.ImageBorrow t scope := by
  constructor
  intro i j fit
  rw [miller_address pc]
  rw [miller_bytes start t i] at fit
  exact h.code (.miller i) j fit

theorem ImageBorrow.conj {start t : Cpu} {scope : BorrowScope}
    (h : ImageBorrow start scope) (pc : t.rip = conjBase start.rip) :
    BlsFp12Conjugate.X86_64.ImageBorrow t scope := by
  constructor
  intro i j fit
  rw [conj_address pc]
  exact h.code (.conj i) j fit

theorem ImageBorrow.mul {start t : Cpu} {scope : BorrowScope}
    (h : ImageBorrow start scope) (pc : t.rip = mulBase start.rip) :
    BlsFp12MulStandard.X86_64.ImageBorrow t scope := by
  constructor
  intro i j fit
  rw [mul_address pc]
  exact h.code (.mul i) j fit

theorem ImageBorrow.final {start t : Cpu} {scope : BorrowScope}
    (h : ImageBorrow start scope) (pc : t.rip = finalBase start.rip) :
    BlsFinalExponentiation.X86_64.ImageBorrow t scope := by
  constructor
  intro i j fit
  rw [final_address pc]
  exact h.code (.final i) j fit

inductive Path (start : Cpu) (a : Authority) :
    Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : Path start a s [] s
  | wrapper {s t : Cpu} {es : List Event}
      (path : LinkedReplay (X86_64.wrapper start.rip) a s es t) :
      Path start a s es t
  | register {s t : Cpu} {es : List Event}
      (path : LinkedReplay (X86_64.registerFamily start.rip) a s es t) :
      Path start a s es t
  | g1 {child s t : Cpu} {es : List Event}
      {inner : Authority} (subset : Subset inner a)
      (pc : child.rip = g1Base start.rip)
      (path : BlsG1Affine.X86_64.Path child inner s es t) :
      Path start a s es t
  | g2 {child s t : Cpu} {es : List Event}
      {inner : Authority} (subset : Subset inner a)
      (pc : child.rip = g2Base start.rip)
      (path : BlsG2Affine.X86_64.Path child inner s es t) :
      Path start a s es t
  | miller {child s t : Cpu} {es : List Event}
      {inner : Authority} (subset : Subset inner a)
      (pc : child.rip = millerBase start.rip)
      (path : BlsMillerLoop.X86_64.Path child inner s es t) :
      Path start a s es t
  | conj {child s t : Cpu} {es : List Event}
      {inner : Authority} (subset : Subset inner a)
      (pc : child.rip = conjBase start.rip)
      (path : BlsFp12Conjugate.X86_64.Path child inner s es t) :
      Path start a s es t
  | mul {child s t : Cpu} {es : List Event}
      {inner : Authority} (subset : Subset inner a)
      (pc : child.rip = mulBase start.rip)
      (path : BlsFp12MulStandard.X86_64.Path child inner s es t) :
      Path start a s es t
  | final {child s t : Cpu} {es : List Event}
      {inner : Authority} (subset : Subset inner a)
      (pc : child.rip = finalBase start.rip)
      (path : BlsFinalExponentiation.X86_64.Path child inner s es t) :
      Path start a s es t
  | append {s mid t : Cpu} {xs ys : List Event}
      (front : Path start a s xs mid)
      (back : Path start a mid ys t) :
      Path start a s (xs ++ ys) t

inductive ScheduledPath (start : Cpu) (a : Authority) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : ScheduledPath start a env tick s [] s
  | wrapper {tick : Nat} {s t : Cpu} {es : List Event}
      (path : LinkedSchedule (X86_64.wrapper start.rip) a env tick s es t) :
      ScheduledPath start a env tick s es t
  | register {tick : Nat} {s t : Cpu} {es : List Event}
      (path : LinkedSchedule (X86_64.registerFamily start.rip) a env tick s es t) :
      ScheduledPath start a env tick s es t
  | g1 {tick : Nat} {child s t : Cpu} {es : List Event}
      {inner : Authority} (subset : Subset inner a)
      (pc : child.rip = g1Base start.rip)
      (path : BlsG1Affine.X86_64.ScheduledPath child inner env tick s es t) :
      ScheduledPath start a env tick s es t
  | g2 {tick : Nat} {child s t : Cpu} {es : List Event}
      {inner : Authority} (subset : Subset inner a)
      (pc : child.rip = g2Base start.rip)
      (path : BlsG2Affine.X86_64.ScheduledPath child inner env tick s es t) :
      ScheduledPath start a env tick s es t
  | miller {tick : Nat} {child s t : Cpu} {es : List Event}
      {inner : Authority} (subset : Subset inner a)
      (pc : child.rip = millerBase start.rip)
      (path : BlsMillerLoop.X86_64.ScheduledPath child inner env tick s es t) :
      ScheduledPath start a env tick s es t
  | conj {tick : Nat} {child s t : Cpu} {es : List Event}
      {inner : Authority} (subset : Subset inner a)
      (pc : child.rip = conjBase start.rip)
      (path : BlsFp12Conjugate.X86_64.ScheduledPath child inner env tick s es t) :
      ScheduledPath start a env tick s es t
  | mul {tick : Nat} {child s t : Cpu} {es : List Event}
      {inner : Authority} (subset : Subset inner a)
      (pc : child.rip = mulBase start.rip)
      (path : BlsFp12MulStandard.X86_64.ScheduledPath child inner env tick s es t) :
      ScheduledPath start a env tick s es t
  | final {tick : Nat} {child s t : Cpu} {es : List Event}
      {inner : Authority} (subset : Subset inner a)
      (pc : child.rip = finalBase start.rip)
      (path : BlsFinalExponentiation.X86_64.ScheduledPath child inner env tick s es t) :
      ScheduledPath start a env tick s es t
  | append {tick : Nat} {s mid t : Cpu} {xs ys : List Event}
      (front : ScheduledPath start a env tick s xs mid)
      (back : ScheduledPath start a env (tick + xs.length) mid ys t) :
      ScheduledPath start a env tick s (xs ++ ys) t

variable {start s t : Cpu} {a : Authority} {es : List Event} {scope : BorrowScope}

omit [FeatureProfile] in
theorem sub_authority {inner : Authority} (h : ScopedAuthority scope a)
    (sub : Subset inner a) : ScopedAuthority scope inner :=
  ⟨fun p r => h.read p (sub.read p r),fun p w => h.write p (sub.write p w),
   fun p x => h.exec p (sub.exec p x)⟩

theorem Path.rights (p : Path start a s es t) (rights : ScopedAuthority scope a) :
    ∀ e ∈ es, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction p with
  | nil => simp
  | wrapper path | register path => exact path.borrowed_accesses rights
  | g1 sub _ path | g2 sub _ path | miller sub _ path | conj sub _ path | mul sub _ path | final sub _ path => exact path.rights (sub_authority rights sub)
  | append _ _ first second =>
    intro e hit
    exact (List.mem_append.mp hit).elim (first e) (second e)

theorem Path.platform (p : Path start a s es t) : platformState t = platformState s := by
  induction p with
  | nil => rfl
  | wrapper path | register path => exact path.keeps_platform
  | g1 _ _ path | g2 _ _ path | miller _ _ path | conj _ _ path | mul _ _ path | final _ _ path => exact path.platform
  | append _ _ first second => exact second.trans first

theorem Path.scheduled (p : Path start a s es t) (env : Environment scope)
    (rights : ScopedAuthority scope a) (held : ImageBorrow start scope)
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ n, ScheduledPath start a env tick {s with mem := m} es {t with mem := n} ∧
      KeepsBorrowed scope t.mem.read n.read := by
  induction p generalizing tick m with
  | nil => exact ⟨m,.nil _ _,same⟩
  | wrapper path =>
    obtain ⟨n,h,r⟩ := path.scheduled env rights (fun _ => held.code .wrapper) tick m same
    exact ⟨n,.wrapper h,r⟩
  | register path =>
    obtain ⟨n,h,r⟩ := path.scheduled env rights (fun _ => held.code .wrapper) tick m same
    exact ⟨n,.register h,r⟩
  | g1 sub pc path =>
    obtain ⟨n,h,r⟩ := path.scheduled env (sub_authority rights sub) (held.g1 pc) tick m same
    exact ⟨n,.g1 sub pc h,r⟩
  | g2 sub pc path =>
    obtain ⟨n,h,r⟩ := path.scheduled env (sub_authority rights sub) (held.g2 pc) tick m same
    exact ⟨n,.g2 sub pc h,r⟩
  | miller sub pc path =>
    obtain ⟨n,h,r⟩ := path.scheduled env (sub_authority rights sub) (held.miller pc) tick m same
    exact ⟨n,.miller sub pc h,r⟩
  | conj sub pc path =>
    obtain ⟨n,h,r⟩ := path.scheduled env (sub_authority rights sub) (held.conj pc) tick m same
    exact ⟨n,.conj sub pc h,r⟩
  | mul sub pc path =>
    obtain ⟨n,h,r⟩ := path.scheduled env (sub_authority rights sub) (held.mul pc) tick m same
    exact ⟨n,.mul sub pc h,r⟩
  | final sub pc path =>
    obtain ⟨n,h,r⟩ := path.scheduled env (sub_authority rights sub) (held.final pc) tick m same
    exact ⟨n,.final sub pc h,r⟩
  | @append _ _ _ xs _ _ _ first second =>
    obtain ⟨mid,h,r⟩ := first tick m same
    obtain ⟨n,u,v⟩ := second (tick + xs.length) mid r
    exact ⟨n,.append h u,v⟩

#print axioms ImageBorrow.g1
#print axioms ImageBorrow.g2
#print axioms ImageBorrow.miller
#print axioms ImageBorrow.conj
#print axioms ImageBorrow.mul
#print axioms ImageBorrow.final
#print axioms sub_authority
#print axioms Path.rights
#print axioms Path.platform
#print axioms Path.scheduled

end Crypto.BlsPairingCheck.X86_64
