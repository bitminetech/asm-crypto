import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEncodeCall
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTranscriptEncode

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs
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

open Transcript (source scalar scalar_base record)

structure Start (y : Bool) (l : BlobRow) (p : Placement) (base : BitVec 64) (s : CPU) : Prop where
  idx : s.mem.read64 (s.reg 2 + 40) = BitVec.ofNat 64 l.index
  array : s.reg (if y then 8 else 27) = (if y then l.ys else l.zs).base
  cursor : s.reg 24 = (record l.scratch l.count l.index).base + 48#64
  profile : p ∈ riscvShaCalls
  pc : s.pc = base + BitVec.ofNat 64 (offset y)
  code : Placed.Installed p base s
  entry : CodeGrants (Calls.bytes p) base s
  read : (Access.read (s.reg 2 + 40) .double).permitted s.mem = true

variable {y : Bool} {l : BlobRow} {p : Placement} {base : BitVec 64} {s t : CPU}

theorem Start.trace (h : Start y l p base s) (g : Start y l p base t) (stack : s.reg 2 = t.reg 2) :
    log y s = log y t := by
  have pc := h.pc.trans g.pc.symm
  have eq (u : CPU) : log y u = Crypto.Poly1305.RISCV64.observations (ops y) u ++
      [[Access.fetch (u.pc + BitVec.ofNat 64 (size y)) 4]] := by cases y <;> rfl
  rw [eq,eq,same_trace _ _ _ pc stack,pc]

theorem Start.enter (h : Start y l p base s) :
    let u := launch y p base s
    Path p base s (log y s) u ∧
    u.pc = Serializer.target base ∧ u.reg 1 = Serializer.link base y ∧
    u.reg 10 = (source l.scratch l.count l.index y).base ∧
    u.reg 11 = (scalar l.scratch l.count l.index y).base ∧
    u.reg 2 = s.reg 2 ∧ u.mem = s.mem := by
  obtain ⟨path,pos,ret,inp,out,sp,mem⟩ := run y base s h.profile h.pc h.code h.entry h.read
  rw [arg0,h.idx,h.array,BitVec.add_comm] at inp
  rw [arg1,h.cursor,BitVec.add_assoc] at out
  refine ⟨path,?_,?_,?_,?_,sp,mem⟩
  · rw [pos,Serializer.target,BitVec.sub_eq_add_neg];rfl
  · rw [ret];cases y <;> rfl
  · rw [inp];cases y
    · exact l.z_base
    · exact l.y_base
  · rw [out,← scalar_base];cases y <;> rfl

#print axioms Start.trace
#print axioms Start.enter
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs
