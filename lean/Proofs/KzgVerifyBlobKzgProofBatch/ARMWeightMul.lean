import Proofs.KzgBatchInverse.ARMReturned
import Proofs.KzgVerifyBlobKzgProofBatch.PowerProgress

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Multiply
open Crypto.Baseline (Address Region Authority BorrowScope)

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Crypto.Kzg.FrMul.ARM64
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Weights (cell Write)
open Crypto.AES128CTR.ARM64 (PublicRegisters)

abbrev Log := List InstructionObservation
def cost := 219
def out (s : State) := execute s

variable {base : Address} {c d : Invocation base} {r : Region} {n i : Nat} {p : Bool}

structure Run (c : Invocation base) (log : Log) : Prop where
  path : Crypto.Poly1305.ARM64.Replay (program base) c.cpu code log (out c.cpu)
  length : log.length = cost
  returned : Crypto.Kzg.BatchInverse.ARM64.ChildReturn c.cpu (out c.cpu)

theorem stored (c : Invocation base) (x y : Fr)
    (left : residue c.cpu.mem (leftRegion c.cpu).base = encodeValue x)
    (right : residue c.cpu.mem (rightRegion c.cpu).base = encodeValue y)
    (dest : resultRegion c.cpu = cell r n i p) :
    Write r n i p c.cpu.mem (out c.cpu).mem (x*y) := by
  have effect := Crypto.Kzg.BatchInverse.ARM64.Multiply.effect c x y left right
  rw [dest] at effect
  refine ⟨?_,effect.result⟩
  intro q _ free
  exact effect.frame q free

theorem pair (c d : Invocation base)
    (stack : c.cpu.sp = d.cpu.sp)
    (left : c.cpu.readReg64 .x0 = d.cpu.readReg64 .x0)
    (right : c.cpu.readReg64 .x1 = d.cpu.readReg64 .x1)
    (dest : c.cpu.readReg64 .x2 = d.cpu.readReg64 .x2)
    (link : c.cpu.readReg64 .lr = d.cpu.readReg64 .lr) :
    ∃ log, Run c log ∧ Run d log := by
  obtain ⟨es,a⟩ := Crypto.Kzg.BatchInverse.ARM64.Multiply.native c
  obtain ⟨fs,b⟩ := Crypto.Kzg.BatchInverse.ARM64.Multiply.native d
  have same : PublicRegisters (publicArgs false) c.cpu d.cpu := by
    refine ⟨c.pc.trans d.pc.symm,stack,?_⟩
    intro reg hit
    change reg ∈ [0#5,1#5,2#5,30#5] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl
    · exact left
    · exact right
    · exact dest
    · exact link
  have eq := public_trace a b same
  subst fs
  have len : es.length = cost := a.event_count.trans verified_code.1
  exact ⟨es,⟨a,len,Crypto.Kzg.BatchInverse.ARM64.Multiply.returned c⟩,b,len,Crypto.Kzg.BatchInverse.ARM64.Multiply.returned d⟩

#print axioms stored
#print axioms pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Multiply
