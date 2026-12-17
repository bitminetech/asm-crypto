import Proofs.KzgComputeKzgProof.RISCVOpeningCaller
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

open EthLib.Cryptography.Kzg (TrustedSetup)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
variable {st st' : TrustedSetup} {rom : Region → Prop}
variable {es fs gs : List (List Access)}
variable {j : Session c} {j' : Session d}


def ActiveBytes (c : Context) (u : CPU) : Prop :=
  ∀ p, c.frame.area.Contains p ∨ c.req.writable p →
    u.mem.canRead p 1 = true ∧ u.mem.canWrite p 1 = true

theorem Answer.access (h : Answer c st s) (k : Link c) : ActiveBytes c (exitState s) := by
  intro p hp
  have entry : available c.req c.frame p :=
    hp.elim Or.inr (fun w => .inl (.inr w))
  change (view (exitState s)).canRead p 1 = true ∧ (view (exitState s)).canWrite p 1 = true
  rw [h.memory k]
  exact ⟨h.ready.read p entry,h.ready.write p hp⟩

theorem point_local (same : Public c d) (a : Invocation rom j st) (b : Invocation rom j' st')
    (eq : point c = point d)
    (poly : c.req.eval.polynomial (view c.entry) = d.req.eval.polynomial (view d.entry)) :
    ∃ u v fs, Finished j fs u ∧ Finished j' fs v ∧
      fs.length ≤ instructionBound c ∧ Result c st u ∧ Result d st' v ∧ ActiveBytes c u ∧ ActiveBytes d v := by
  obtain ⟨s,t,es,p,q,h,g,n⟩ := through_linear same a b eq poly
  obtain ⟨events,bound⟩ := exit_public same h g
  have left := p.finish h.exit_path
  have right := q.finish g.exit_path
  rw [← events] at right
  refine ⟨_,_,_,left,right,?_,h.result a.link,g.result b.link,h.access a.link,g.access b.link⟩
  rw [List.length_append,← bound_eq j j']
  exact Nat.add_le_add n bound

open Crypto.RISCV64.SailPort
open Crypto.BlsClearCofactor.RISCV64 (Retirement)
variable {base : Address}

def PointScheduled (a : Caller base) (env : a.Environment) (es : Events) (t : CPU) (n : Machine) :=
  (∃ body tail m u, es = body ++ tail ∧ History (a.platform.session env) body m u ∧
    SailRun a.ctx.base env.schedule body.length m u tail n t ∧
    Retirement env.schedule body.length m u tail n t) ∧
    StateAgrees n t ∧ SystemRegistersAgree a.platform.machine n

theorem point_realize (a : Caller base) (env : a.Environment)
    (path : Finished (a.platform.session env) es u) (res : Result a.ctx a.setup u) (ok : ActiveBytes a.ctx u) :
    ∃ t n, PointScheduled a env es t n ∧ Outcome a t ∧ Allowed (a.platform.session env) es ∧ ActiveBytes a.ctx t := by
  obtain ⟨v,m,mem,r,body,tail,n,start,parts,prior,run⟩ := path
  have reg (i) : a.ctx.entry.reg i = a.platform.cpu.reg i := by rw [a.platform.seen];rfl
  refine ⟨{u with mem := mem},m,⟨⟨body,tail,n,start,parts,prior,run,run.retirement⟩,r.state,r.system⟩,
    ⟨?_,res.pc.trans (reg _),res.stack.trans (reg _),fun i => (res.saved i).trans (reg _),
    r.platform _ (.inl rfl),r.platform _ (.inr rfl),?_⟩,r.allowed,?_⟩
  · have out := res.output.keep (k := mem) (a.ready env).initial.ready.layout.valid
      (fun p hp => r.held.owned p (.inr hp))
    have eq : a.ctx.req = request a.platform.cpu := by rw [Context.req,a.platform.seen];rfl
    rw [eq,view,a.platform.seen] at out
    exact Request.Result.original a.platform.area out
  · intro p hp no
    exact (r.held.agree.memory p hp).symm.trans (r.held.shared p (hp.resolve_right no))
  · intro p hp
    exact ⟨(r.held.read p (.inr hp)).trans (ok p hp).1,(r.held.write p hp).trans (ok p hp).2⟩

theorem point_pair (a b : Caller base) (ea : a.Environment) (eb : b.Environment)
    (same : SameCaller a b) :
    ∃ u v es m n, PointScheduled a ea es u m ∧ PointScheduled b eb es v n ∧ es.length ≤ instructionBound a.ctx ∧
      Outcome a u ∧ Outcome b v ∧ Allowed (a.platform.session ea) es ∧ Allowed (b.platform.session eb) es ∧
      ActiveBytes a.ctx u ∧ ActiveBytes b.ctx v := by
  have other := b.ready eb
  rw [← same.2.1] at other
  obtain ⟨_,_,e,x,y,n,l,r,oa,ob⟩ := point_local same.1 (a.ready ea) other same.2.2.1 same.2.2.2
  obtain ⟨u,i₁,p,g,h,g₁⟩ := point_realize a ea x l oa
  obtain ⟨v,i₂,q,i,k,g₂⟩ := point_realize b eb y r ob
  exact ⟨u,v,e,i₁,i₂,p,q,n,g,i,h,k,g₁,g₂⟩

#print axioms point_pair
end Crypto.Kzg.ProofImpl.RISCV64
