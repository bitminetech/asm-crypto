import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcArgs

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

def offset (y : Bool) : Nat := if y then 520 else 506
def size (y : Bool) : Nat := if y then 12 else 10
def call (y : Bool) : Call := (offset y + size y,"crypto_kzg_fr_to_bytes",-6720)

def ops (y : Bool) : List Op :=
  [if y then add 11 24 32 else mov 11 24,ins (.load .double 17 2 40) 2,
    ins (.slli 10 17 5),ins (.add 10 10 (if y then 8 else 27)) 2]

theorem linked (y : Bool) {p : Placement} (profile : p ∈ riscvShaCalls) :
    Placed.checkFragment p (offset y) ((ops y).map core) = true ∧ call y ∈ riscvCalls := by
  have all : riscvShaCalls.all (fun q =>
      Placed.checkFragment q (offset y) ((ops y).map core)) = true := by cases y <;> decide +kernel
  exact ⟨List.all_eq_true.mp all p profile,by cases y <;> decide +kernel⟩

def arg0 (y : Bool) (s : CPU) := (s.mem.read64 (s.reg 2 + 40) <<< 5) + s.reg (if y then 8 else 27)
def arg1 (y : Bool) (s : CPU) := s.reg 24 + if y then 32#64 else 0#64

theorem effect (y : Bool) (s : CPU) :
    let t := execute (ops y) s
    t.reg 10 = arg0 y s ∧ t.reg 11 = arg1 y s ∧
    t.pc = s.pc + BitVec.ofNat 64 (size y) ∧ t.reg 2 = s.reg 2 ∧ t.mem = s.mem := by
  cases y <;> simp (config := {decide := true}) [execute,ops,arg0,arg1,size,
    add,mov,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Crypto.RISCV64.Width.load,CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc]

open Crypto.Poly1305.RISCV64 (observations)
open Crypto.RISCV64 (Access)
open Crypto.AES128CTR.RISCV64 (DataGrants)

theorem same_trace (y : Bool) (s t : CPU) (pc : s.pc = t.pc) (work : s.reg 2 = t.reg 2) :
    observations (ops y) s = observations (ops y) t := by
  simp [CPU.reg] at work
  cases y <;> simp (config := {decide := true}) [observations,ops,add,mov,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg,pc,work]

theorem granted (y : Bool) (s : CPU) (read : (Access.read (s.reg 2 + 40) .double).permitted s.mem = true) :
    DataGrants ((ops y).map core) s := by
  cases y <;> simp (config := {decide := true}) [DataGrants,ops,add,mov,ins,lift,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.AES128CTR.RISCV64.Op.step,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg]
  all_goals exact read

#print axioms same_trace
#print axioms granted
#print axioms linked
#print axioms effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs
