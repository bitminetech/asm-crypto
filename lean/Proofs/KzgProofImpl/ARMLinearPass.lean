import Proofs.KzgProofImpl.ARMLinearEntry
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

open Crypto.ARM64.Linked (LinkedExecution)

structure LinearPass (c : Context) (st : TrustedSetup) (u t : State) (fs : List (InstructionObservation)) : Prop where
  path : c.Path u fs t
  ret : ChildReturn u t
  preserved : Preserved c.req c.frame (view u) (view t)
  result : c.req.Result st (view c.entry) (view t)

theorem Transit.linear_pass (a : Transit c .linear s u es)
    (h : Admitted rom c st u)
    (run : G1Lincomb.ARM64.LocalPath (linearCtx c u) (linearCtx c u).entry fs v)
    (res : G1Lincomb.ARM64.Result (linearCtx c u) v) :
    ∃ t, LinearPass c st u t fs := by
  have l := a.push.active.ready.layout
  have eq : (linearCtx c u).req = c.req.combination := a.linear_request
  have answer := res.output
  rw [eq] at answer

  have walk : LinkedExecution (G1Lincomb.ARM64.programs u.pc) (linearCtx c u).entry fs v := run.1
  obtain ⟨t,p,seen,frame⟩ := Crypto.BlsFp12Mul.ARM64.restore_linked_path
    (scope := linearScope c.req c.frame) walk u rfl
  subst v
  have path : c.Path u fs t := by
    rw [a.push.pc] at p
    exact embed_linear p

  have stable : ReturnFrame c.req c.frame (view u) (view t) c.req.combination.writable :=
    ⟨fun p hp no => frame p (fun x => x.elim hp no)⟩
  have held := stable.keep l (fun _ x => l.linear_writable x)
  have ret : ChildReturn u t :=
    ⟨res.pc,res.stack,res.live,
    res.saved 2,
    res.saved 3,
    res.saved 4,
    res.saved 5,
    res.saved 6,
    res.saved 7,
    res.saved 8,
    res.saved 9,
    res.saved 10⟩
  have val := ((stable.value l).residue_eq l.valid.value rfl).trans h.value
  have val' : residue (restrictMem (linearScope c.req c.frame) (view t)) c.req.y =
      FrInverse.encodeValue (c.req.eval.answer (view c.entry)) := by
    simpa only [residue,readLimbs,restricted_read64] using val
  exact ⟨t,path,ret,held,Request.Result.restore _ (h.data.finish val' answer)⟩

theorem linear_pair (same : Public c d) (a : Transit c .linear s u es) (b : Transit d .linear t v es)
    (l : Admitted rom c st u) (r : Admitted rom d st' v)
    (eq : point c = point d)
    (poly : c.req.eval.polynomial (view c.entry) = d.req.eval.polynomial (view d.entry)) :
    ∃ x y fs, LinearPass c st u x fs ∧ LinearPass d st' v y fs ∧
      fs.length ≤ G1Lincomb.ARM64.instructionBound 4096 := by
  have p : (linearCtx c u).req = c.req.combination := a.linear_request
  have q : (linearCtx d v).req = d.req.combination := b.linear_request
  have pub : G1Lincomb.ARM64.Public (linearCtx c u) (linearCtx d v) := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [p,q,same.req]
    · change G1Lincomb.ARM64.layoutAt u = G1Lincomb.ARM64.layoutAt v
      rw [G1Lincomb.ARM64.layoutAt,G1Lincomb.ARM64.layoutAt,a.push.stack,b.push.stack,same.stack]
    · change u.pc = v.pc
      rw [a.push.pc,b.push.pc,same.base]
    · rw [p]
      exact l.data.scalars r.data same.req eq poly
  obtain ⟨_,_,fs,f,g,n,x,y⟩ := G1Lincomb.ARM64.local_pair pub l.call r.call (show u.readReg64 .lr = v.readReg64 .lr by rw [a.push.ret,b.push.ret,same.base])
  obtain ⟨_,j⟩ := a.linear_pass l f x
  obtain ⟨_,k⟩ := b.linear_pass r g y
  exact ⟨_,_,fs,j,k,n⟩

#print axioms linear_pair

end Crypto.Kzg.ProofImpl.ARM64
