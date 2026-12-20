import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketPoints

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketCount
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.Poly1305.RISCV64 (Op execute CodeGrants)
open Crypto.AES128CTR.RISCV64 (observations DataGrants)
open Crypto.AES128CTR.RISCV64.Op (core)
open Crypto.BlsXmd.RISCV64 (ins lift add li)
open Crypto.RISCV64 (Instruction)


def ops : List Op :=
  [lift (.lui 5 524288),add 5 5 640,
    ins (.add 24 21 5),li 5 2,ins (.store .double 5 24 0)]

def cpu (s : CPU) := execute ops s
def log (s : CPU) : Events := observations (ops.map core) s

theorem linked {q : Placement} (profile : q ∈ riscvShaCalls) :
    Placed.checkFragment q 1026 (ops.map core) = true := by
  have all : (riscvShaCalls).all (fun k => Placed.checkFragment k 1026 (ops.map core)) = true := by
    decide +kernel
  exact List.all_eq_true.mp all _ profile


theorem effect (s : CPU) :
    let t := cpu s
    t.pc = s.pc + 18#64 ∧ t.reg 2 = s.reg 2 ∧
    t.reg 24 = s.reg 21 + 524928#64 ∧ t.reg 21 = s.reg 21 ∧
    t.mem = s.mem.write64 (s.reg 21 + 524928#64) 2#64 := by
  unfold cpu
  simp (config := {decide := true}) [execute,ops,add,li,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Crypto.RISCV64.Width.store,CPU.advance,CPU.write,CPU.put,CPU.reg,BitVec.add_assoc]

#print axioms linked
#print axioms effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketCount
