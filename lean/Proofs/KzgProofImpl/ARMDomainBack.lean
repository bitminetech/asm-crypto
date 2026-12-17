import Proofs.KzgProofImpl.ARMDomainStart
namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

open Crypto.Kzg.QuotientInDomain (Generated domain)
open Crypto.KzgBitReversal (address_in_arena)
open EthLib.Cryptography.Kzg (TrustedSetup)
open Crypto.Kzg.Domain.Qualified.ARM64 (table frame scope)
variable {es fs : List (InstructionObservation)} {m : Arm64.Memory}

theorem domain_returns {base : Address} (r : Domain.Qualified.ARM64.Result base u t) : ChildReturn u t :=
  ⟨r.returns,r.abi.stack,r.live,
    congrFun r.abi.nonvolatile 1,
    congrFun r.abi.nonvolatile 2,
    congrFun r.abi.nonvolatile 3,
    congrFun r.abi.nonvolatile 4,
    congrFun r.abi.nonvolatile 5,
    congrFun r.abi.nonvolatile 6,
    congrFun r.abi.nonvolatile 7,
    congrFun r.abi.nonvolatile 8,
    congrFun r.abi.nonvolatile 9⟩

theorem Transit.domain_value (a : Transit c .domain s u es) (r : Domain.Qualified.ARM64.Result (Edge.receiver c.base .domain) u t) :
    Generated c.req.roots (view t) := by
  have roots : c.req.roots.base = u.readReg64 .x0 := by rw [← a.table_eq];rfl
  intro i j
  rw [roots]

  have value := congrArg (fun w : Vector UInt8 32 => w[j.val]) (r.value i)
  simpa only [Crypto.Kzg.Domain.Qualified.ARM64.outputWord,Vector.getElem_ofFn] using value


theorem Transit.domain_frame (a : Transit c .domain s u es)
    (stable : ∀ p, ¬(scope (Edge.receiver c.base .domain) u).exclusive p → (view t).cells p = (view u).cells p) :
    ReturnFrame c.req c.frame (view u) (view t) c.req.roots.Contains := by
  refine ⟨fun p off no => stable p (fun x => ?_)⟩
  rcases x with x|x
  · exact off (a.domain_child.inside p x)
  · exact no (a.table_eq ▸ x)

structure DomainDone (c : Context) (s t : State) : Prop where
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

structure Seed (c : Context) (m : Arm64.Memory) (t : State) : Prop where
  index : AtIndex c t 0 (startPC .shift)
  shared : Crypto.Kzg.ProofImpl.Fixed c.req m (view t)
  output : residue (view t) c.req.y = FrInverse.encodeValue (c.req.eval.answer m)
  pending : Pending c.req (c.req.eval.atZ m) (c.req.eval.answer m) (view t) 0
    (c.req.eval.polynomial m) domain

theorem Seed.finish {st : TrustedSetup} {L : Loop} (a : Seed c m s) (ok : c.req.Setup st m)
    (b : Loops L c s t (c.req.eval.atZ m) (c.req.eval.answer m) (c.req.eval.polynomial m) domain es) :
    ReadyLinear c.req st m (view t) := by
  obtain ⟨_,_,_,p,q,r,h⟩ := b.effect
  exact Crypto.Kzg.ProofImpl.prepared a.index.running.active.ready.layout.valid ok a.shared a.output p q r h

#print axioms Seed.finish

end Crypto.Kzg.ProofImpl.ARM64
