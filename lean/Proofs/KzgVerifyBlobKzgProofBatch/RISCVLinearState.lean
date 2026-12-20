import Proofs.KzgVerifyBlobKzgProofBatch.LinearHeader
import Proofs.KzgG1Lincomb.RISCVExit
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)


open Crypto.Baseline (Region Address)
open Weights (headAddress fill store_headers work_address)
open Crypto.Kzg.G1Lincomb.RISCV64 (request)
open Crypto.Poly1305.RISCV64 (execute_append)

def written (s : CPU) :=
  (s.mem.write64 (buffer s) (s.reg 23)).write64
    (buffer s + 8#64) (37160#64 + (s.reg 23 <<< 5))

theorem effect (l : Linear) (s : CPU) :
    let t := execute (ops l) s
    t.reg 10 = points l s ∧ t.reg 11 = scalars l s ∧
    t.reg 12 = buffer s ∧ t.reg 13 = buffer s + 8#64 ∧
    t.reg 14 = dest l s ∧ t.pc = s.pc + 50#64 ∧
    t.reg 2 = s.reg 2 ∧ t.mem = written s := by
  obtain ⟨d,p,w,n,b,pos,sp,m⟩ := fetched l s
  have result := prepared (execute (fetch l) s)
  simp only [d,p,w,n,b,pos,sp,m,BitVec.add_assoc] at result
  obtain ⟨a0,a1,a2,a3,a4,last,stack,ram⟩ := result
  rw [ops,List.append_assoc,execute_append]
  exact ⟨a0,a1,a2,a3,a4,last,stack,ram⟩

structure Layout (l : Linear) (r : Region) (n : Nat) (s : CPU) : Prop where
  count : s.reg 23 = BitVec.ofNat 64 n
  work : s.reg 21 = r.base + 8#64
  ps : points l s = (l.request r n).points
  xs : scalars l s = (l.request r n).scalars
  msm : buffer s = headAddress r n

variable {l : Linear} {r : Region} {n : Nat} {s : CPU}

theorem Layout.dest_eq (h : Layout l r n s) : dest l s = (l.request r n).result := by
  rw [dest,h.work,BitVec.add_assoc]
  cases l <;> rfl

theorem Layout.fill_eq (h : Layout l r n s) :
    written s = fill r n s.mem := by
  rw [written,h.count,h.msm,store_headers]

theorem Layout.args (h : Layout l r n s) :
    request (execute (ops l) s) n (37160 + 32*n) = l.request r n := by
  obtain ⟨a,b,c,d,e,_⟩ := effect l s
  let t := execute (ops l) s
  change (⟨t.reg 10,t.reg 11,t.reg 12,t.reg 13,t.reg 14,n,37160 + 32*n⟩ : G1Lincomb.Request) = _
  unfold t
  rw [a,b,c,d,e,h.ps,h.xs,h.msm,h.dest_eq,work_address r n l]
  rfl

#print axioms effect
#print axioms Layout.dest_eq
#print axioms Layout.fill_eq
#print axioms Layout.args
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs
