import Proofs.KzgProofImpl.X86EndFrame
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

structure Invocation (rom : Region → Prop) (j : Session c) (st : TrustedSetup) : Prop where
  initial : Initial j st
  link : Link c
  placed : Placed rom j
  linear : LinearCode j

theorem Invocation.enter (a : Invocation rom j st)
    (start : Progress j es s) (h : CombinedArgs c st (view c.entry) s)
    (p : Transit c .linear s u fs) :
    Progress j (es ++ fs) u ∧ Admitted rom c st u := by
  have prior := start.append p.path p.keep.frame
  obtain ⟨m,g⟩ := prior
  have place := a.placed u p.push.pc p.push.stack p.linear_request g.frame
  exact ⟨⟨m,g⟩,p.admit_linear h place a.initial.image⟩

theorem Invocation.after (a : Invocation rom j st)
    (p : Transit c .linear s u fs) (before : Progress j es u) (child : LinearPass c st u t gs) :
    Progress j (es ++ gs) t ∧ Answer c st t := by
  obtain ⟨prior,active⟩ := p.progress_linear before a.linear child
  obtain ⟨running,pc⟩ := p.push.resume child.ret active
  refine ⟨prior,active.ready,running.live,running.regs.stack,pc,active.saved,child.result,?_⟩
  obtain ⟨_,g⟩ := prior
  exact a.link.intact active.ready g.frame

def linearBound (j : Session c) (o : Session d) :=
  (((28 + evalCost c) + domainCost c) + loopCost (nativeLoop j o) c) + 21 +
    G1Lincomb.X86_64.instructionBound 4096

theorem through_linear (same : Public c d) (a : Invocation rom j st) (b : Invocation rom j' st')
    (eq : point c = point d)
    (poly : c.req.eval.polynomial (view c.entry) = d.req.eval.polynomial (view d.entry)) :
    ∃ u v fs, Progress j fs u ∧ Progress j' fs v ∧
      Answer c st u ∧ Answer d st' v ∧ fs.length ≤ linearBound j j' := by
  obtain ⟨s,t,e,ea,eb,h,g,m⟩ := from_entry same a.initial b.initial eq
  obtain ⟨u,v,f,x,y,n⟩ := transit_pair (k := .linear) h.running g.running same
    (by intro he;cases he) (by intro he;cases he) (a.initial.image.target _) (b.initial.image.target _) h.pc g.pc
  obtain ⟨pa,l⟩ := a.enter ea h x
  obtain ⟨pb,r⟩ := b.enter eb g y
  obtain ⟨_,_,gs,left,right,k⟩ := linear_pair same x y l r eq poly
  obtain ⟨xa,la⟩ := a.after x pa left
  obtain ⟨yb,lb⟩ := b.after y pb right
  refine ⟨_,_,_,xa,yb,la,lb,?_⟩
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add m n) k

#print axioms through_linear

end Crypto.Kzg.ProofImpl.X86_64
