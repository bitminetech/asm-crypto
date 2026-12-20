import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTransferBody

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 24000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Crypto.Kzg.VerifyImpl.RISCV64
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (Instruction)
open Crypto.BlsXmd.RISCV64 (ins lift mov add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)

def selectOps : Piece → List Op
  | .generator => [ins (.auipc 5 4096),add 5 5 1492,mov 29 5,add 30 18 464,li 7 12]
  | .one => [ins (.auipc 29 4096),add 29 29 970,add 29 29 56,add 30 18 560,li 7 6]
  | .proofs => [lift (.lui 5 524288),add 5 5 64,ins (.add 5 5 21) 2,mov 29 5,add 30 24 8,li 7 18]
  | .twist => [ins (.auipc 5 4096),add 5 5 1028,mov 29 5,add 30 24 584,li 7 24]
  | .real => [ins (.auipc 29 4096),add 29 29 698,add 29 29 56,add 30 24 776,li 7 6]

def origin (base : BitVec 64) (s : CPU) : Piece → BitVec 64
  | .generator => base + 6448#64
  | .one => base + 6016#64
  | .proofs => s.reg 21 + 524352#64
  | .twist => base + 6256#64
  | .real => base + 6016#64
def destAddr (s : CPU) : Piece → BitVec 64
  | .generator => s.reg 18 + 464#64
  | .one => s.reg 18 + 560#64
  | .proofs => s.reg 24 + 8#64
  | .twist => s.reg 24 + 584#64
  | .real => s.reg 24 + 776#64

theorem selected_code (c : Piece) {p : Placement} (placed : p ∈ riscvShaCalls) :
    Placed.checkFragment p (start c) ((selectOps c).map core) = true := by
  have all : (riscvShaCalls).all (fun q => Placed.checkFragment q (start c) ((selectOps c).map core)) = true := by
    cases c <;> decide +kernel
  exact List.all_eq_true.mp all _ placed

def selected (c : Piece) (s : CPU) := execute (selectOps c) s

theorem effect (c : Piece) (s : CPU) (base : BitVec 64)
    (pc : s.pc = base + BitVec.ofNat 64 (start c)) :
    let t := selected c s
    t.reg 29#5 = origin base s c ∧ t.reg 30#5 = destAddr s c ∧
    t.reg 7#5 = BitVec.ofNat 64 (chunk c).words ∧ t.pc = base + BitVec.ofNat 64 (body c) ∧
    t.reg 2 = s.reg 2 ∧ t.mem = s.mem := by
  cases c <;> simp (config := {decide := true}) [selected,execute,selectOps,ins,lift,li,mov,add,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.put,CPU.advance,CPU.reg,pc,origin,destAddr,start,body,chunk,Chunk.words,BitVec.add_assoc]
  all_goals simp [BitVec.add_comm]

#print axioms selected_code
#print axioms effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport
