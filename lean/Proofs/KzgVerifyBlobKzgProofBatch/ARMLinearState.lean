import Proofs.KzgVerifyBlobKzgProofBatch.LinearHeader
import Proofs.KzgG1Lincomb.ARMExit
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)


open Crypto.Baseline (Region Address)
open Weights (headAddress fill store_headers work_address)
open Crypto.Kzg.G1Lincomb.ARM64 (request)
open Crypto.Poly1305.ARM64 (run_append)

def written (s : State) :=
  (s.mem.write64 (buffer s) (s.readReg64 .x25)).write64
    (buffer s + 8#64) (37160#64 + (s.readReg64 .x25 <<< 5))

theorem effect (l : Linear) (s : State) (read : Read l s) (write : Store (runDecoded (fetch l) s)) :
    let t := runDecoded (ops l) s
    t.readReg64 .x0 = points l s ∧ t.readReg64 .x1 = scalars l s ∧
    t.readReg64 .x2 = buffer s ∧ t.readReg64 .x3 = buffer s + 8#64 ∧
    t.readReg64 .x4 = dest l s ∧ t.pc = s.pc + 64#64 ∧
    t.sp = s.sp ∧ t.mem = written s ∧ t.status = s.status := by
  obtain ⟨d,p,w,n,b,pos,sp,m,ok⟩ := fetched l s read
  have result := prepared (runDecoded (fetch l) s) write
  simp only [d,p,w,n,b,pos,sp,m,ok,BitVec.add_assoc] at result
  obtain ⟨a0,a1,a2,a3,a4,last,stack,health,ram⟩ := result
  rw [ops,List.append_assoc,run_append]
  exact ⟨a0,a1,a2,a3,a4,last,stack,ram,health⟩

structure Layout (l : Linear) (r : Region) (n : Nat) (s : State) : Prop where
  count : s.readReg64 .x25 = BitVec.ofNat 64 n
  work : s.readReg64 .x23 = r.base + 8#64
  ps : points l s = (l.request r n).points
  xs : scalars l s = (l.request r n).scalars
  msm : buffer s = headAddress r n

variable {l : Linear} {r : Region} {n : Nat} {s : State}

theorem Layout.dest_eq (h : Layout l r n s) : dest l s = (l.request r n).result := by
  rw [dest,h.work,BitVec.add_assoc]
  cases l <;> rfl

theorem Layout.fill_eq (h : Layout l r n s) :
    written s = fill r n s.mem := by
  rw [written,h.count,h.msm,store_headers]

theorem Layout.args (h : Layout l r n s) (read : Read l s) (write : Store (runDecoded (fetch l) s)) :
    request (runDecoded (ops l) s) n (37160 + 32*n) = l.request r n := by
  obtain ⟨a,b,c,d,e,_⟩ := effect l s read write
  rw [request,a,b,c,d,e,h.ps,h.xs,h.msm,h.dest_eq,work_address r n l]
  rfl

#print axioms effect
#print axioms Layout.dest_eq
#print axioms Layout.fill_eq
#print axioms Layout.args
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs
