import Proofs.KzgBatchInverse.RISCVReturned
import Proofs.KzgVerifyBlobKzgProofBatch.PowerProgress

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Multiply
open Crypto.Baseline (Address Region Authority BorrowScope)

open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort


open Crypto.Kzg.FrMul.RISCV64
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Weights (cell Write)
open Crypto.Poly1305.RISCV64 (execute PublicFlow)

abbrev Log := List (List Access)
def cost := program.length
def out (s : CPU) := execute program s

variable {base : Address} {c d : Invocation base} {r : Region} {n i : Nat} {p : Bool}

structure Run (c : Invocation base) (log : Log) : Prop where
  path : Crypto.Poly1305.RISCV64.Replay FrMul.riscvInstructions base c.cpu program log (out c.cpu)
  length : log.length = cost
  returned : Crypto.Kzg.BatchInverse.RISCV64.ChildReturn c.cpu (out c.cpu)

theorem stored (c : Invocation base) (x y : Fr)
    (left : residue c.cpu.mem (leftRegion c.cpu).base = encodeValue x)
    (right : residue c.cpu.mem (rightRegion c.cpu).base = encodeValue y)
    (dest : resultRegion c.cpu = cell r n i p)
    (away : (stackRegion c.cpu).Disjoint r) :
    Write r n i p c.cpu.mem (out c.cpu).mem (x*y) := by
  have effect := Crypto.Kzg.BatchInverse.RISCV64.Multiply.effect c x y left right
  rw [dest] at effect
  refine ⟨?_,effect.result⟩
  intro q hit free
  exact (effect.frame q free).trans
    (Crypto.Kzg.BatchInverse.RISCV64.Multiply.stack_effect c q (fun bad => away q ⟨bad,hit⟩))

theorem pair (c d : Invocation base)
    (stack : c.cpu.reg 2 = d.cpu.reg 2)
    (left : c.cpu.reg 10 = d.cpu.reg 10)
    (right : c.cpu.reg 11 = d.cpu.reg 11)
    (dest : c.cpu.reg 12 = d.cpu.reg 12)
    (link : c.cpu.reg 1 = d.cpu.reg 1) :
    ∃ log, Run c log ∧ Run d log := by
  obtain ⟨es,a⟩ := Crypto.Kzg.BatchInverse.RISCV64.Multiply.native c
  obtain ⟨fs,b⟩ := Crypto.Kzg.BatchInverse.RISCV64.Multiply.native d
  have same : PublicFlow initialRegisters c.cpu d.cpu := by
    refine ⟨c.pc.trans d.pc.symm,?_⟩
    intro reg hit
    simp only [initialRegisters,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl
    · exact link
    · exact stack
    · exact left
    · exact right
    · exact dest
  have eq := a.observations_eq.trans ((public_trace same).trans b.observations_eq.symm)
  subst fs
  have len : es.length = cost := a.event_count
  exact ⟨es,⟨a,len,Crypto.Kzg.BatchInverse.RISCV64.Multiply.returned c⟩,b,len,Crypto.Kzg.BatchInverse.RISCV64.Multiply.returned d⟩

#print axioms stored
#print axioms pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Multiply
