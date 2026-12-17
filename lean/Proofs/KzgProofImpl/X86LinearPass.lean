import Proofs.KzgProofImpl.X86LinearEntry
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

open EthLib.Cryptography.Kzg (TrustedSetup)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
variable {st st' : TrustedSetup} {rom : Region → Prop}
variable {es fs gs : List (Event)}
variable {j : Session c} {j' : Session d}

structure LinearPass (c : Context) (st : TrustedSetup) (u t : Cpu) (fs : List (Event)) : Prop where
  path : G1Lincomb.X86_64.LocalPath (linearCtx c u) u fs t
  ret : ChildReturn u t
  preserved : Preserved c.req c.frame (view u) (view t)
  result : c.req.Result st (view c.entry) (view t)

theorem Transit.linear_pass (a : Transit c .linear s u es)
    (h : Admitted rom c st u)
    (run : G1Lincomb.X86_64.LocalPath (linearCtx c u) (linearCtx c u).entry fs v)
    (res : G1Lincomb.X86_64.Result (linearCtx c u) v) :
    ∃ t, LinearPass c st u t fs := by
  have l := a.push.active.ready.layout
  have eq : (linearCtx c u).req = c.req.combination := a.linear_request
  have answer := res.output
  rw [eq] at answer

  have stable : ReturnFrame c.req c.frame (view u) (view v) c.req.combination.writable := by
    refine ⟨fun p hp no => Evaluate.X86_64.same_cells (run.keeps_unwritable p ?_)⟩
    intro w
    exact w.2.elim (fun x => hp (a.linear_child.area.inside p x)) no
  have held := stable.keep l (fun _ x => l.linear_writable x)
  have ret : ChildReturn u v :=
    ⟨res.pc,res.stack,res.live,
    res.saved 0,
    res.saved 1,
    res.saved 2,
    res.saved 3,
    res.saved 4,
    res.saved 5⟩
  have val := ((stable.value l).residue_eq l.valid.value rfl).trans h.value
  exact ⟨v,run,ret,held,h.data.finish val answer⟩

theorem linear_pair (same : Public c d) (a : Transit c .linear s u es) (b : Transit d .linear t v es)
    (l : Admitted rom c st u) (r : Admitted rom d st' v)
    (eq : point c = point d)
    (poly : c.req.eval.polynomial (view c.entry) = d.req.eval.polynomial (view d.entry)) :
    ∃ x y fs, LinearPass c st u x fs ∧ LinearPass d st' v y fs ∧
      fs.length ≤ G1Lincomb.X86_64.instructionBound 4096 := by
  have p : (linearCtx c u).req = c.req.combination := a.linear_request
  have q : (linearCtx d v).req = d.req.combination := b.linear_request
  have pub : G1Lincomb.X86_64.Public (linearCtx c u) (linearCtx d v) := by
    refine ⟨?_,?_,?_,same.adx,?_⟩
    · rw [p,q,same.req]
    · change G1Lincomb.X86_64.layoutAt u = G1Lincomb.X86_64.layoutAt v
      rw [G1Lincomb.X86_64.layoutAt,G1Lincomb.X86_64.layoutAt,a.push.stack,b.push.stack,same.stack]
    · change u.rip = v.rip
      rw [a.push.pc,b.push.pc,same.base,same.adx]
    · rw [p]
      exact l.data.scalars r.data same.req eq poly
  obtain ⟨_,_,fs,f,g,n,x,y⟩ := G1Lincomb.X86_64.local_pair pub l.call r.call
  obtain ⟨_,j⟩ := a.linear_pass l f x
  obtain ⟨_,k⟩ := b.linear_pass r g y
  exact ⟨_,_,fs,j,k,n⟩

#print axioms linear_pair

end Crypto.Kzg.ProofImpl.X86_64
