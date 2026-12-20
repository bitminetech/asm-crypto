import Proofs.KzgVerifyBlobKzgProofBatch.Coordinates
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcCall
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVHashPair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEvalPair

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)


open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (observations)
open PointArgs (Path)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)

structure Frame (l : Layout) (s : CPU) : Prop where
  row : s.reg 24 = BitVec.ofNat 64 l.row.index
  blobs : s.reg 18 = l.row.input.base
  keys : s.reg 19 = l.commitments.base
  scratch : s.reg 21 = l.row.poly.base
  challenges : s.reg 27 = l.row.zs.base
  values : s.reg 8 = l.row.ys.base

theorem Frame.buffer {l : Layout} {s : CPU} (h : Frame l s) :
    arg2 s = l.row.temp.base := by
  rw [arg2,h.scratch,BlobRow.temp_base]

theorem challenge {p : Placement} (base : Addr) (s : CPU)
    (profile : p ∈ riscvShaCalls) (pc : s.pc = base + BitVec.ofNat 64 (offset false))
    (code : Placed.Installed p base s) (entry : CodeGrants (Calls.bytes p) base s)
    (write : (Access.write (arg2 s) .double).permitted s.mem = true) {l : Layout} (h : Frame l s) :
    let t := launch false p base s
    Path p base s (log false s) t ∧
    t.pc = target p (call false) base ∧ t.reg 1 = link 4 (call false) base ∧
    Hash.Args l (s.reg 2#5) t ∧
    t.reg 2 = s.reg 2 ∧ t.mem = s.mem.write64 (l.row.temp.base) (capacity false) := by
  obtain ⟨path,pos,lr,a0,a1,a2,a3,sp,mem⟩ := run false base s profile pc code entry write
  rw [h.buffer] at mem a2
  refine ⟨path,pos,lr,?_,sp,mem⟩
  refine ⟨sp,?_,?_,a2,?_⟩
  · erw [a0,arg0,if_neg (by decide),h.row,h.blobs,BitVec.add_comm]
    exact l.row.source_base
  · erw [a1,arg1,if_neg (by decide),h.row,h.keys]
    exact (l.row.point l.commitments false).source_base
  · erw [a3,arg3,if_neg (by decide),h.row,h.challenges,BitVec.add_comm]
    exact l.row.z_base

theorem evaluate {p : Placement} (base : Addr) (s : CPU)
    (profile : p ∈ riscvShaCalls) (pc : s.pc = base + BitVec.ofNat 64 (offset true))
    (code : Placed.Installed p base s) (entry : CodeGrants (Calls.bytes p) base s)
    (write : (Access.write (arg2 s) .double).permitted s.mem = true) {l : Layout} (h : Frame l s) :
    let t := launch true p base s
    Path p base s (log true s) t ∧
    t.pc = target p (call true) base ∧ t.reg 1 = link 4 (call true) base ∧
    Evaluate.RISCV64.request t = l.row.evaluation ∧
    t.reg 2 = s.reg 2 ∧ t.mem = s.mem.write64 (l.row.temp.base) (capacity true) := by
  obtain ⟨path,pos,lr,a0,a1,a2,a3,sp,mem⟩ := run true base s profile pc code entry write
  rw [h.buffer] at mem a2
  refine ⟨path,pos,lr,?_,sp,mem⟩
  unfold Evaluate.RISCV64.request BlobRow.evaluation
  erw [a0,a1,a2,a3]
  simp only [arg0,arg1,arg3,if_true,h.row,h.challenges,h.scratch,h.values]
  rw [BitVec.add_comm _ l.row.zs.base,BitVec.add_comm _ l.row.ys.base,BlobRow.z_base,BlobRow.y_base]

#print axioms Frame.buffer
#print axioms challenge
#print axioms evaluate
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate
