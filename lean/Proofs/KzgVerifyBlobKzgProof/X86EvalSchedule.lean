import Proofs.KzgVerifyBlobKzgProof.X86DomainNested

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.Evaluate.X86_64

open Crypto.Baseline X86
open Crypto.X86_64 (Environment Event ReportedAccess)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Kzg.Domain.Qualified.X86_64 (Parent Nested nested)

variable {sc : BorrowScope} {c : Context} {u : Cpu} {es : List Event}

inductive NestedEval (c : Context) (env : Environment sc) :
    Nat → Cpu → List Event → Cpu → Prop where
  | compose {tick : Nat} {s m t u : Cpu} {e f : List Event}
      (pre : Schedule c.adx c.base c.auth env tick s (preludeTrace c) m)
      (child : Nested c.profile c.domain env (tick+(preludeTrace c).length) m e t)
      (post : Schedule c.adx c.base c.auth env (tick+(preludeTrace c).length+e.length) t f u) :
      NestedEval c env tick s ((preludeTrace c ++ e) ++ f) u

theorem entry_parent (e : Entry c (quiet c) (callee c).mem) (g : ScopedAuthority sc c.auth) :
    Parent e.call sc := by
  have d := e.resources.dispatched
  exact ⟨fun q h => g.read q (d.readable e.resources.domain q h).2.1,
    fun q h => g.write q (d.writable q h).2.1⟩

theorem BlobRun.permitted (h : BlobRun c u es) (g : ScopedAuthority sc c.auth) :
    ∀ e ∈ es, CallAccess sc (ReportedAccess e.1 e.2.1 e.2.2) := by
  cases h with
  | compose a v last =>
    intro ev member
    rcases List.mem_append.mp member with prev | tail
    · rcases List.mem_append.mp prev with pre | child
      · exact a.resources.dispatched.path.borrowed_accesses g ev pre
      · exact (entry_parent a g).access (v.run.safe.2 ev child)
    · exact last.path.borrowed_accesses g ev tail

theorem silent_overlay {e : Entry c (quiet c) (callee c).mem} {t : Cpu} (v : Visit e es t) (p : Val) :
    (overlay c (callee c) t).mem.read p = t.mem.read p := by
  by_cases owned : c.scope.protected p
  · exact overlay_in _ _ _ p owned
  rw [overlay_out _ _ _ p owned]
  exact (QuotientInDomain.X86_64.DomainSerial.frame v.run p (fun _ _ => rfl)
    (fun h => owned (.inr (e.resources.dispatched.own p h)))).symm

theorem BlobRun.scheduled (h : BlobRun c u es) (env : Environment sc)
    (rights : ScopedAuthority sc c.auth) (held : CodeHeld c.adx c.base sc)
    (tick : Nat) (m : Mem) (same : KeepsBorrowed sc c.entry.mem.read m.read) :
    ∃ n, NestedEval c env tick {c.entry with mem := m} es {u with mem := n} ∧
      KeepsBorrowed sc u.mem.read n.read := by
  cases h with
  | @compose e f mid out a v last =>
    obtain ⟨m1,p1,k1⟩ := a.resources.dispatched.path.scheduled env rights held tick m same
    obtain ⟨m2,p2,k2⟩ := Crypto.Kzg.Domain.Qualified.X86_64.nested (silent := a.ambient) (fun _ _ => rfl) (entry_parent a rights)
      v.run env (tick+(preludeTrace c).length) m1 k1
    have agree : KeepsBorrowed sc (overlay c (callee c) mid).mem.read m2.read :=
      fun q hq => (k2 q hq).trans (silent_overlay v q).symm
    obtain ⟨m3,p3,k3⟩ := last.path.scheduled env rights held (tick+(preludeTrace c).length+e.length) m2 agree
    exact ⟨m3,.compose p1 p2 p3,k3⟩

#print axioms entry_parent
#print axioms BlobRun.permitted
#print axioms silent_overlay
#print axioms BlobRun.scheduled

end Crypto.Kzg.Evaluate.X86_64
