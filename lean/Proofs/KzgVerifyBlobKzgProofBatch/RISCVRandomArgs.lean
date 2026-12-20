import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.RandomArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)

def offset (reduce : Bool) : Nat := if reduce then 586 else 578
def size (reduce : Bool) : Nat := if reduce then 10 else 4
def call (reduce : Bool) : Call :=
  if reduce then (596,"crypto_kzg_fr_from_digest",-7312) else (582,"crypto_sha256",17936)

def ops (reduce : Bool) : List Op :=
  if reduce then [lift (.lui 5 524288),ins (.add 11 21 5),mov 10 24]
  else [ins (.load .double 10 2 24) 2,mov 11 24]

theorem linked (reduce : Bool) {p : Placement} (profile : p ∈ riscvShaCalls) :
    Placed.checkFragment p (offset reduce) ((ops reduce).map core) = true ∧ call reduce ∈ riscvCalls := by
  have all : riscvShaCalls.all (fun q =>
      Placed.checkFragment q (offset reduce) ((ops reduce).map core)) = true := by cases reduce <;> decide +kernel
  exact ⟨List.all_eq_true.mp all p profile,by cases reduce <;> decide +kernel⟩

def arg0 (reduce : Bool) (s : CPU) := if reduce then s.reg 24 else s.mem.read64 (s.reg 2 + 24)
def arg1 (reduce : Bool) (s : CPU) := if reduce then s.reg 21 + 524288#64 else s.reg 24

theorem effect (reduce : Bool) (s : CPU) :
    let t := execute (ops reduce) s
    t.reg 10 = arg0 reduce s ∧ t.reg 11 = arg1 reduce s ∧
    t.pc = s.pc + BitVec.ofNat 64 (size reduce) ∧ t.reg 2 = s.reg 2 ∧ t.mem = s.mem := by
  cases reduce <;> simp (config := {decide := true}) [execute,ops,arg0,arg1,size,
    mov,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Crypto.RISCV64.Width.load,CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc]

open Crypto.Poly1305.RISCV64 (observations)
open Crypto.RISCV64 (Access)
open Crypto.AES128CTR.RISCV64 (DataGrants)

theorem same_trace (reduce : Bool) (s t : CPU) (pc : s.pc = t.pc) (work : s.reg 2 = t.reg 2) :
    observations (ops reduce) s = observations (ops reduce) t := by
  simp [CPU.reg] at work
  cases reduce <;> simp (config := {decide := true}) [observations,ops,mov,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg,pc,work]

theorem granted (reduce : Bool) (s : CPU) (read : (Access.read (s.reg 2 + 24) .double).permitted s.mem = true) :
    DataGrants ((ops reduce).map core) s := by
  cases reduce <;> simp (config := {decide := true}) [DataGrants,ops,mov,ins,lift,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.AES128CTR.RISCV64.Op.step,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg]
  all_goals exact read

#print axioms granted
#print axioms same_trace
#print axioms linked
#print axioms effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.RandomArgs
