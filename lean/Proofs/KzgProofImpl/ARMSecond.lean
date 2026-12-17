import Proofs.KzgProofImpl.ARMEndFrame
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

open EthLib.Cryptography.Kzg (TrustedSetup)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
variable {st st' : TrustedSetup} {rom : Region → Prop}
variable {es fs gs : List (InstructionObservation)}

structure Invocation (rom : Region → Prop) (c : Context) (st : TrustedSetup) : Prop where
  initial : Initial c st
  link : Link c
  placed : Placed rom c

theorem Invocation.enter (a : Invocation rom c st)
    (start : PrefixPath c s es) (h : CombinedArgs c st (view c.entry) s)
    (p : Transit c .linear s u fs) :
    PrefixPath c u (es ++ fs) ∧ Admitted rom c st u := by
  have prior := start.append p.path p.keep.frame
  have place := a.placed u p.push.pc p.push.stack p.linear_request prior.frame prior.path.keeps_permissions
  exact ⟨prior,p.admit_linear h place⟩

theorem Invocation.after (a : Invocation rom c st)
    (p : Transit c .linear s u fs) (before : PrefixPath c u es) (child : LinearPass c st u t gs) :
    PrefixPath c t (es ++ gs) ∧ Answer c st t := by
  obtain ⟨prior,active⟩ := p.progress_linear before child
  obtain ⟨running,pc⟩ := p.push.resume child.ret active
  refine ⟨prior,active.ready,running.live,running.regs.stack,pc,active.saved,child.result⟩

def linearBound (c : Context) :=
  (((28 + evalCost c) + domainCost) + loopCost (nativeLoop c) c) + 21 +
    G1Lincomb.ARM64.instructionBound 4096

theorem through_linear (same : Public c d) (a : Invocation rom c st) (b : Invocation rom d st')
    (eq : point c = point d)
    (poly : c.req.eval.polynomial (view c.entry) = d.req.eval.polynomial (view d.entry)) :
    ∃ u v fs, PrefixPath c u fs ∧ PrefixPath d v fs ∧
      Answer c st u ∧ Answer d st' v ∧ fs.length ≤ linearBound c := by
  obtain ⟨s,t,e,ea,eb,h,g,m⟩ := from_entry same a.initial b.initial eq
  obtain ⟨u,v,f,x,y,n⟩ := transit_pair (k := .linear) h.running g.running same
    (by intro he;cases he) (by intro he;cases he) trivial trivial h.pc g.pc
  obtain ⟨pa,l⟩ := a.enter ea h x
  obtain ⟨pb,r⟩ := b.enter eb g y
  obtain ⟨_,_,gs,left,right,k⟩ := linear_pair same x y l r eq poly
  obtain ⟨xa,la⟩ := a.after x pa left
  obtain ⟨yb,lb⟩ := b.after y pb right
  refine ⟨_,_,_,xa,yb,la,lb,?_⟩
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add m n) k

#print axioms through_linear

end Crypto.Kzg.ProofImpl.ARM64
