import Proofs.KzgG1Lincomb.X86Local

set_option autoImplicit false
namespace Crypto.Kzg.G1Lincomb.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event platformState ReportedAccess Environment)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.Kzg.FrPow.X86_64 (abiPlatform)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.X86_64 (local_memory_effect)
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

inductive Schedule (adx : Bool) (base : Val) (a : Authority) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | main {k s t es} (path : LinkedSchedule (mainFamily adx base) a env k s es t) :
      Schedule adx base a env k s es t
  | scalar {k s t es inner} (sub : Crypto.BlsFp6Mul.X86_64.Subset inner a)
      (p : Crypto.Kzg.FrCanonical.X86_64.LinkedSchedule (receiver adx base .canonical) inner env k s es t) :
      Schedule adx base a env k s es t
  | add {k s t es} (profile : adx = false)
      (p : LinkedSchedule (Crypto.BlsG1Add.Standard.X86_64.family (receiver adx base .sum)) a env k s es t) :
      Schedule adx base a env k s es t
  | addADX {k s t es} (profile : adx = true)
      (p : LinkedSchedule (Crypto.BlsG1Add.Standard.X86_64.ADX.family (receiver adx base .sum)) a env k s es t) :
      Schedule adx base a env k s es t
  | append {k s t u es fs} (first : Schedule adx base a env k s es t)
      (last : Schedule adx base a env (k + es.length) t fs u) : Schedule adx base a env k s (es ++ fs) u

variable {adx : Bool} {base : Val} {a : Authority} {s t : Cpu} {es : List Event} {scope : BorrowScope}

private theorem platform {s t : Cpu} (e : platformState t = platformState s) :
    abiPlatform t = abiPlatform s :=
  congrArg (fun x => (x.1,x.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2)) e

theorem Walk.keeps_platform (p : Walk adx base a s es t) : abiPlatform t = abiPlatform s := by
  induction p with
  | main p => exact platform p.keeps_platform
  | scalar _ p | add _ p | addADX _ p => exact platform p.keeps_platform
  | append _ _ x y => exact y.trans x

theorem Walk.keeps_unwritable (p : Walk adx base a s es t) (ptr : Val) (no : ¬a.writable ptr) :
    t.mem.read ptr = s.mem.read ptr := by
  induction p with
  | main p => exact p.keeps_unwritable ptr no
  | scalar sub p => exact p.keeps_unwritable ptr (fun h => no (sub.write ptr h))
  | add _ p | addADX _ p => exact p.keeps_unwritable ptr no
  | append _ _ x y => exact y.trans x

def Held {I : Type} (f : Crypto.X86_64.Linked.Family I) (sc : BorrowScope) :=
  ∀ r, ∀ j < byteLength (f.bytes r), sc.protected (f.address r + BitVec.ofNat 64 j)

structure CodeHeld (adx : Bool) (base : Val) (scope : BorrowScope) : Prop where
  main : Held (mainFamily adx base) scope
  scalar : ∀ r : Crypto.Kzg.FrCanonical.X86_64.Image, ∀ j < byteLength r.bytes,
    scope.protected (r.address (receiver adx base .canonical) + BitVec.ofNat 64 j)
  add : adx = false → Held (Crypto.BlsG1Add.Standard.X86_64.family (receiver adx base .sum)) scope
  addADX : adx = true → Held (Crypto.BlsG1Add.Standard.X86_64.ADX.family (receiver adx base .sum)) scope

private theorem scoped_subset {inner : Authority} (s : Crypto.BlsFp6Mul.X86_64.Subset inner a)
    (r : ScopedAuthority scope a) : ScopedAuthority scope inner :=
  ⟨fun p h => r.read p (s.read p h),fun p h => r.write p (s.write p h),fun p h => r.exec p (s.exec p h)⟩

theorem Walk.borrowed_accesses (p : Walk adx base a s es t) (rights : ScopedAuthority scope a) :
    ∀ e ∈ es, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction p with
  | main p | add _ p | addADX _ p => exact p.borrowed_accesses rights
  | scalar sub p => exact p.borrowed_accesses (scoped_subset sub rights)
  | append _ _ x y =>
    intro e present
    exact (List.mem_append.mp present).elim (x e) (y e)

theorem Walk.scheduled (p : Walk adx base a s es t) (env : Environment scope)
    (rights : ScopedAuthority scope a) (held : CodeHeld adx base scope)
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, Schedule adx base a env tick {s with mem := m} es {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction p generalizing tick m with
  | main p =>
    obtain ⟨o,path,h⟩ := p.scheduled env rights held.main tick m same
    exact ⟨o,.main path,h⟩
  | scalar sub p =>
    obtain ⟨o,path,h⟩ := p.scheduled env (scoped_subset sub rights) held.scalar tick m same
    exact ⟨o,.scalar sub path,h⟩
  | add e p =>
    obtain ⟨o,path,h⟩ := p.scheduled env rights (held.add e) tick m same
    exact ⟨o,.add e path,h⟩
  | addADX e p =>
    obtain ⟨o,path,h⟩ := p.scheduled env rights (held.addADX e) tick m same
    exact ⟨o,.addADX e path,h⟩
  | @append s t u first last _ _ x y =>
    obtain ⟨n,p,h⟩ := x tick m same
    obtain ⟨o,q,l⟩ := y (tick + first.length) n h
    exact ⟨o,.append p q,l⟩

#print axioms Walk.scheduled
end Crypto.Kzg.G1Lincomb.X86_64
