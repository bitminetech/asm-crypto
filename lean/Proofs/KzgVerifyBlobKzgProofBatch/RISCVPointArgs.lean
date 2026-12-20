import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDispatch
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLoops


set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 9000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Reg Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins li lift)
open Crypto.Keccak256 (byteLength)
open Crypto.AES128CTR.RISCV64 (decodeChunk)

def offset (proof : Bool) := if proof then 300 else 170
def src (proof : Bool) : Reg := if proof then 20 else 19
def dst (proof : Bool) : Reg := if proof then 26 else 25
def ops (proof : Bool) : List Op :=
  [li 5 48 4,.mul false 10 24 5,ins (.add 10 10 (src proof)) 2,
   li 5 144 4,.mul false 11 24 5,ins (.add 11 11 (dst proof)) 2]

def call (proof : Bool) : Call := (offset proof + 20,"crypto_kzg_validate_g1",-4448)

theorem linked (proof : Bool) :
    checkFragment (offset proof) ((ops proof).map Crypto.AES128CTR.RISCV64.Op.core) = true ∧
      call proof ∈ riscvCalls := by
  cases proof <;> decide +kernel

theorem effect (proof : Bool) (s : CPU) :
    let t := execute (ops proof) s
    t.reg 10 = s.reg 24 * 48#64 + s.reg (src proof) ∧
    t.reg 11 = s.reg 24 * 144#64 + s.reg (dst proof) ∧
    t.reg 24 = s.reg 24 ∧ t.reg 23 = s.reg 23 ∧
    t.pc = s.pc + 20#64 ∧ t.reg 2 = s.reg 2 ∧ t.mem = s.mem := by
  cases proof <;> simp (config := {decide := true}) [execute,ops,src,dst,li,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    BitVec.add_assoc,CPU.advance,CPU.reg,CPU.put]
  all_goals simp [BitVec.ofNat_mul]

theorem same_trace (proof : Bool) (s t : CPU) (pc : s.pc = t.pc) :
    observations (ops proof) s = observations (ops proof) t := by
  simp (config := {decide := true}) [observations,ops,li,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,pc]

theorem replay (proof : Bool) (s : CPU) (base : BitVec 64)
    (pc : s.pc = base + BitVec.ofNat 64 (offset proof)) (image : CodeLoadedAt base s)
    (entry : Crypto.Poly1305.RISCV64.CodeGrants riscvInstructions base s) :
    Replay base s (observations (ops proof) s) (execute (ops proof) s) := by
  have grants : Crypto.AES128CTR.RISCV64.DataGrants
      ((ops proof).map Crypto.AES128CTR.RISCV64.Op.core) s := by
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact fragment_replay (linked proof).1 pc image entry grants

#print axioms linked
#print axioms effect
#print axioms same_trace
#print axioms replay
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointArgs
