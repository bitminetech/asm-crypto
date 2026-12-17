import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVLoop
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVCallSetup

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 hiding run
open Crypto.Kzg.FrInverse.RISCV64 (run)
open Crypto.X25519.Invert.RISCV64 (Op scalar)

theorem index_effect (s : CPU) (b : Buffers) (q : Request) (i : Fin q.n)
    (v : b.Valid q) (p : b.Payload q s.mem)
    (ptr : s.reg 18#5 = b.commitmentIndices.data)
    (cursor : s.reg 6#5 = BitVec.ofNat 64 i.val)
    (count : s.reg 24#5 = BitVec.ofNat 64 q.m) :
    let u := run (readIndex ++ indexBad) s
    u.pc = s.pc + (if q.commitmentIndices[i.val].toNat < q.m then 14#64 else 298#64) ∧
    u.mem = s.mem ∧ ∀ r : Reg, r ≠ 7#5 → u.reg r = s.reg r := by
  have address : (BitVec.ofNat 64 i.val <<< 3) + b.commitmentIndices.data =
      (b.commitmentIndices.item 8 i.val).base :=
    (BitVec.add_comm _ _).trans (b.commitmentIndices.shifted _ 3)
  have range := p.in_range v i
  unfold Request.indexOK at range
  rw [readIndex_bytes,indexBad_bytes]
  simp (config := {decide := true}) [readIndexOps,indexBadOps,run,scalar,Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.load,Branch.taken,BitVec.ult,
    reg_advance,reg_put,BitVec.add_assoc,ptr,cursor,count,address]
  split <;> simp_all [CPU.advance,CPU.put,BitVec.add_assoc]
  · refine ⟨by omega,?_⟩
    intro r ne
    change (s.put 7#5 (s.mem.read64 (b.commitmentIndices.item 8 i.val).base)).reg r = _
    simp [reg_put,ne]
    intro h
    rw [h]
    exact (reg_zero s).symm
  · intro r ne
    change (s.put 7#5 (s.mem.read64 (b.commitmentIndices.item 8 i.val).base)).reg r = _
    simp [reg_put,ne]
    intro h
    rw [h]
    exact (reg_zero s).symm

#print axioms index_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
