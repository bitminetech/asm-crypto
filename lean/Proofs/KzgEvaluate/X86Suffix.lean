import Proofs.KzgEvaluate.X86Core
import Proofs.KzgEvaluate.X86Prelude

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000



open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace callAt)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)


open Crypto.Kzg.Evaluate.Image
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.BlsG1Mul.Standard.X86_64 (called)

variable {c d : Context} {s t u v : Cpu}

open Crypto.X86_64 (byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def Intact (c : Context) (s : Cpu) :=
  s.mem.readSize .q (c.entry.regs.get .rsp) = c.entry.mem.readSize .q (c.entry.regs.get .rsp)

theorem Intact.next {es : List Event} (h : Intact c s) (k : Link c) (path : c.Path s es t) :
    Intact c t := by
  apply Eq.trans _ h
  rw [byteView_read64,byteView_read64]
  apply read64_eq_of_cells
  intro j
  have eq := path.keeps_unwritable _ (k.frozen j.val j.isLt)
  simp only [byteView,Arm64.Memory.ofFn,eq]

structure Suffix (c : Context) (s t : Cpu) (es : List Event) : Prop where
  path : c.Path s es t
  result : Result c.entry t

def suffixCost (c : Context) := 2 + coreCost c + 16

theorem suffix_pair (a : ReturnedDomain c s) (b : ReturnedDomain d t) (same : Public c d)
    (point : c.point = d.point) (i : Inputs c) (j : Inputs d) (l : Link c) (r : Link d)
    (p : Intact c s) (q : Intact d t) : ∃ u v es, Suffix c s u es ∧ Suffix d t v es ∧ es.length ≤ suffixCost c := by
  obtain ⟨first,firstCount⟩ := seed_public same a b
  obtain ⟨pa,ha⟩ := a.begin i
  obtain ⟨pb,hb⟩ := b.begin j
  obtain ⟨u,v,es,px,py,x,y,n⟩ := core_pair ha hb same point
  have left : Answer c u := ⟨x.atEnd,x.output,p.next l (pa.append px)⟩
  have right : Answer d v := ⟨y.atEnd,y.output,q.next r (pb.append py)⟩
  obtain ⟨last,lastCount⟩ := exit_public same left right
  refine ⟨exitState u,exitState v,(seedEvents s ++ es) ++ parentTrace leave u,
    ⟨(pa.append px).append (left.exit_path l),left.result l⟩,⟨?_,right.result r⟩,?_⟩
  · rw [first,last]
    exact (pb.append py).append (right.exit_path r)
  · rw [List.length_append,List.length_append,firstCount]
    exact Nat.add_le_add (Nat.add_le_add_left n 2) lastCount

end Crypto.Kzg.Evaluate.X86_64
