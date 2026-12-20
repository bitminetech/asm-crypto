import Proofs.KzgVerifyBlobKzgProofBatch.Loops
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCode
import Proofs.BlsXmd.RISCVProgram
import Proofs.Poly1305.RISCV64TraceFlow

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64 (CPU Reg Instruction Width Branch)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (br ins lift add)
open Crypto.AES128CTR.RISCV64 (decodeChunk)

def spill : Loop → Bool
  | .transcript | .powers => true
  | _ => false

def test (l : Loop) : List Op :=
  if spill l then [ins (.load .double 17 2 40) 2, br .geu 17 23 ((rvSite l).exitDelta - 2)]
  else [br .geu 24 23 (rvSite l).exitDelta]

def back (l : Loop) : List Op :=
  if spill l then [add 17 17 1 2,ins (.store .double 17 2 40) 2,ins (.jump ((rvSite l).backDelta - 4)) 2]
  else [add 24 24 1 2, ins (.jump ((rvSite l).backDelta - 2)) 2]

theorem linked (l : Loop) :
    let a := rvSite l
    byteLength (riscvInstructions.take a.index) = a.offset ∧
    ((riscvInstructions.drop a.index).take (test l).length).mapM decodeChunk =
      some ((test l).map Crypto.AES128CTR.RISCV64.Op.core) ∧
    byteLength (riscvInstructions.take a.backIndex) = a.backOffset ∧
    ((riscvInstructions.drop a.backIndex).take (back l).length).mapM decodeChunk =
      some ((back l).map Crypto.AES128CTR.RISCV64.Op.core) ∧
    a.backOffset + 2 * (back l).length = a.stop := by
  cases l <;> decide +kernel

def index (l : Loop) (s : CPU) := if spill l then s.mem.read64 (s.reg 2 + 40) else s.reg 24

theorem branch (l : Loop) (s : CPU) :
    execute (test l) s =
      { (if spill l then s.put 17 (index l s) else s) with
        pc := s.pc + if (index l s).toNat < (s.reg 23).toNat
          then (if spill l then 6#64 else 4#64) else (rvSite l).exitDelta } := by
  cases l <;> simp (config := {decide := true}) [execute,test,index,rvSite,Site.exitDelta,
    br,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Width.load,BitVec.add_assoc,Branch.taken,BitVec.ult,CPU.advance,CPU.put,CPU.reg]
  all_goals split <;> simp_all

def advanced (l : Loop) (s : CPU) : CPU :=
  if spill l then
    {s.put 17 (s.reg 17 + 1) with mem := s.mem.write64 (s.reg 2 + 40) (s.reg 17 + 1)}
  else s.put 24 (s.reg 24 + 1)

theorem advance (l : Loop) (s : CPU) :
    execute (back l) s = {advanced l s with pc := s.pc + (rvSite l).backDelta} := by
  cases l <;> simp (config := {decide := true}) [execute,back,advanced,rvSite,Site.backDelta,
    add,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Width.store,BitVec.add_assoc,CPU.advance,CPU.put,CPU.reg]
  all_goals rfl

theorem same_trace (l : Loop) (s t : CPU) (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations (test l) s = observations (test l) t ∧
    observations (back l) s = observations (back l) t := by
  cases l <;> simp (config := {decide := true}) [observations,test,back,add,br,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.reg,CPU.put,pc] at sp ⊢
  all_goals simp [sp]

#print axioms linked
#print axioms branch
#print axioms advance
#print axioms same_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops
