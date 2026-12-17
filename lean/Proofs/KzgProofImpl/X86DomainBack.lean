import Proofs.KzgProofImpl.X86DomainStart
namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)
open Crypto.Kzg.BatchInverse.X86_64 (WriteWord)

open Crypto.Kzg.QuotientInDomain (Generated domain)
open Crypto.KzgBitReversal (address_in_arena)
open EthLib.Cryptography.Kzg (TrustedSetup)
open Crypto.Kzg.Domain.Qualified.X86_64 (table frame scope)
variable {es fs : List (Event)} {m : Arm64.Memory}

theorem domain_returns {base : Address} {profile : Domain.Qualified.X86_64.Profile} (r : Domain.Qualified.X86_64.Result profile base u t) : ChildReturn u t :=
  ⟨r.link,r.stack,r.live,
    r.saved 0,
    r.saved 1,
    r.saved 2,
    r.saved 3,
    r.saved 4,
    r.saved 5⟩

theorem Transit.domain_value (a : Transit c .domain s u es) (r : Domain.Qualified.X86_64.Result c.profile (Edge.receiver c.adx c.base .domain) u t) :
    Generated c.req.roots (view t) := by
  have roots : c.req.roots.base = u.regs.get .rdi := by rw [← a.table_eq];rfl
  intro i j
  rw [roots]
  exact r.value i j


theorem Transit.domain_frame (a : Transit c .domain s u es)
    (stable : ∀ p, ¬(scope c.profile (Edge.receiver c.adx c.base .domain) u).exclusive p → (view t).cells p = (view u).cells p) :
    ReturnFrame c.req c.frame (view u) (view t) c.req.roots.Contains := by
  refine ⟨fun p off no => stable p (fun x => ?_)⟩
  rcases x with x|x
  · exact off (a.domain_child.inside p x)
  · exact no (a.table_eq ▸ x)

structure DomainDone (c : Context) (s t : Cpu) : Prop where
  reset : ToReset c t false
  roots : Generated c.req.roots (view t)
  stable : Stable c.req (view s) (view t)

theorem Transit.domain_done (a : Transit c .domain s u es)
    (after : ChildReturn u t) (roots : Generated c.req.roots (view t))
    (frame : ReturnFrame c.req c.frame (view u) (view t) c.req.roots.Contains)
    (active : Active c t) : DomainDone c s t := by
  obtain ⟨run,pc⟩ := a.push.resume after active
  have l := active.ready.layout
  have start : ReturnFrame c.req c.frame (view s) (view u) c.req.roots.Contains :=
    ⟨fun p off _ => a.memory p off⟩
  have both := start.chain frame (fun _ x => x)
  refine ⟨⟨run,pc⟩,roots,both.shared l (fun p x => .inl (l.valid.roots_inside p x)),?_⟩
  intro p hp
  exact both.outside p (mt (l.child p) (l.apart p (.inr (.inr (.inr hp)))))
    (fun x => l.valid.scratchValue p ⟨l.valid.roots_inside p x,hp⟩)

structure Seed (c : Context) (m : Arm64.Memory) (t : Cpu) : Prop where
  index : AtIndex c t 0 (startPC .shift)
  shared : Crypto.Kzg.ProofImpl.Fixed c.req m (view t)
  output : residue (view t) c.req.y = FrInverse.encodeValue (c.req.eval.answer m)
  pending : Pending c.req (c.req.eval.atZ m) (c.req.eval.answer m) (view t) 0
    (c.req.eval.polynomial m) domain

theorem Seed.finish {side : Bool} {st : TrustedSetup} {L : Loop} {hist : List (Event)} (a : Seed c m s) (ok : c.req.Setup st m)
    (b : Loops L side hist c s t (c.req.eval.atZ m) (c.req.eval.answer m) (c.req.eval.polynomial m) domain es) :
    ReadyLinear c.req st m (view t) := by
  obtain ⟨_,_,_,p,q,r,h⟩ := b.effect
  exact Crypto.Kzg.ProofImpl.prepared a.index.running.active.ready.layout.valid ok a.shared a.output p q r h

#print axioms Seed.finish

end Crypto.Kzg.ProofImpl.X86_64
