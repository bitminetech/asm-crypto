import Proofs.KzgBatchInverse.X86Composite

namespace Crypto.Kzg.BatchInverse.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess Environment)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrInverse.Qualified (x86Prefix)
open Crypto.Kzg.FrPow.X86_64 (Wrapper multiplyAddress mulInstructions)
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000

inductive Schedule (adx : Bool) (base : Val) (a : Authority) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | main {k s t es} (run : LinkedSchedule (mainFamily adx base) a env k s es t) : Schedule adx base a env k s es t
  | header {k s t es} (run : LinkedSchedule (Inversion.header (receiver adx base .invert)) a env k s es t) :
      Schedule adx base a env k s es t
  | child {k s t es} (run : Crypto.Kzg.FrPow.X86_64.LinkedSchedule (power adx base) a env k s es t) :
      Schedule adx base a env k s es t
  | append {k s t u es fs} (first : Schedule adx base a env k s es t)
      (last : Schedule adx base a env (k + es.length) t fs u) : Schedule adx base a env k s (es ++ fs) u

structure CodeHeld (adx : Bool) (base : Val) (scope : BorrowScope) : Prop where
  main : ∀ j < byteLength (instructions adx), scope.protected (base + BitVec.ofNat 64 j)
  header : ∀ j < byteLength x86Prefix, scope.protected (receiver adx base .invert + BitVec.ofNat 64 j)
  pow : ∀ (r : Wrapper) j, j < byteLength r.bytes →
    scope.protected (r.address (power adx base) + BitVec.ofNat 64 j)
  mul : ∀ j < byteLength mulInstructions, scope.protected (multiplyAddress (power adx base) + BitVec.ofNat 64 j)

variable {adx : Bool} {base : Val} {a : Authority} {s t : Cpu} {es : List Event} {scope : BorrowScope}

theorem Walk.borrowed_accesses (p : Walk adx base a s es t) (rights : ScopedAuthority scope a) :
    ∀ e ∈ es, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction p with
  | main p | header p | child p => exact p.borrowed_accesses rights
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
    obtain ⟨o,path,h⟩ := p.scheduled env rights (fun _ => held.main) tick m same
    exact ⟨o,.main path,h⟩
  | header p =>
    obtain ⟨o,path,h⟩ := p.scheduled env rights (fun _ => held.header) tick m same
    exact ⟨o,.header path,h⟩
  | child p =>
    obtain ⟨o,path,h⟩ := p.scheduled env rights held.pow held.mul tick m same
    exact ⟨o,.child path,h⟩
  | @append s t u first last _ _ x y =>
    obtain ⟨n,p,h⟩ := x tick m same
    obtain ⟨o,q,l⟩ := y (tick + first.length) n h
    exact ⟨o,.append p q,l⟩

end Crypto.Kzg.BatchInverse.X86_64
