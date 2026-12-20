import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcEnter
import Proofs.KzgVerifyBlobKzgProofBatch.RowHeader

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

structure Start (eval : Bool) (l : Layout) (p : Placement) (base : BitVec 64) (s : CPU) : Prop where
  frame : Frame l s
  valid : l.row.Valid
  profile : p ∈ riscvShaCalls
  pc : s.pc = base + BitVec.ofNat 64 (offset eval)
  code : Placed.Installed p base s
  entry : CodeGrants (Calls.bytes p) base s
  write : (Access.write (arg2 s) .double).permitted s.mem = true

variable {eval : Bool} {l : Layout} {p : Placement} {base : BitVec 64} {s t : CPU}

theorem Start.trace (h : Start eval l p base s) (g : Start eval l p base t) :
    log eval s = log eval t := by
  have pc := h.pc.trans g.pc.symm
  have work := h.frame.scratch.trans g.frame.scratch.symm
  have eq (u : CPU) : log eval u = Crypto.Poly1305.RISCV64.observations (ops eval) u ++
      [[Access.fetch (u.pc + size eval) 4]] := by cases eval <;> rfl
  rw [eq,eq,same_trace _ _ _ pc work,pc]

theorem Start.challenge (h : Start false l p base s) :
    let t := launch false p base s
    Path p base s (log false s) t ∧
    t.pc = target p (call false) base ∧ t.reg 1 = link 4 (call false) base ∧
    Hash.Args l (s.reg 2#5) t ∧
    t.reg 2 = s.reg 2 ∧ l.row.Header s.mem t.mem (capacity false) := by
  obtain ⟨path,pos,lr,info,stack,mem⟩ := Calculate.challenge base s h.profile h.pc h.code h.entry h.write h.frame
  refine ⟨path,pos,lr,info,stack,?_⟩
  rw [mem]
  exact BlobRow.header h.valid _ _

theorem Start.evaluate (h : Start true l p base s) :
    let t := launch true p base s
    Path p base s (log true s) t ∧
    t.pc = target p (call true) base ∧ t.reg 1 = link 4 (call true) base ∧
    Evaluate.RISCV64.request t = l.row.evaluation ∧
    t.reg 2 = s.reg 2 ∧ l.row.Header s.mem t.mem (capacity true) := by
  obtain ⟨path,pos,lr,info,stack,mem⟩ := Calculate.evaluate base s h.profile h.pc h.code h.entry h.write h.frame
  refine ⟨path,pos,lr,info,stack,?_,⟩
  rw [mem]
  exact BlobRow.header h.valid _ _

#print axioms Start.trace
#print axioms Start.challenge
#print axioms Start.evaluate
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate
