import Proofs.KzgVerifyBlobKzgProofBatch.WeightSeed
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSeedOps

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Weights (cell Literal Write usable)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open EthLib.Cryptography.Bls (Fr)

open Crypto.RISCV64 (Instruction Branch Width)
open Crypto.BlsXmd.RISCV64 (ins lift add)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsG1Neg (copiedMemory copied_words_memory copyRegion)

def tick (s : CPU) : CPU :=
  let word := s.mem.read64 (s.reg 29#5)
  let count := s.reg 7#5 + (-1#64)
  let u := ((s.put 28#5 word).put 29#5 (s.reg 29#5 + 8)).put 30#5 (s.reg 30#5 + 8)
  let v := (u.put 7#5 count).write (s.mem.write64 (s.reg 30#5) word)
  {v with pc := s.pc + if count = 0#64 then 18 else 0}

theorem step (s : CPU) : execute cycleOps s = tick s := by
  by_cases last : s.regs[7] + 18446744073709551615#64 = 0#64
  all_goals simp (config := {decide := true}) [execute,cycleOps,ins,lift,add,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Branch.taken,Width.load,Width.store,BitVec.add_assoc,tick,CPU.advance,
    CPU.write,CPU.put,CPU.reg,last]

theorem tick_fields (s : CPU) :
    (tick s).pc = s.pc + (if s.reg 7#5 + (-1#64) = 0#64 then 18 else 0) ∧
    (tick s).reg 29#5 = s.reg 29#5 + 8 ∧ (tick s).reg 30#5 = s.reg 30#5 + 8 ∧
    (tick s).reg 7#5 = s.reg 7#5 + (-1#64) ∧ (tick s).reg 2#5 = s.reg 2#5 ∧
    (tick s).mem = s.mem.write64 (s.reg 30#5) (s.mem.read64 (s.reg 29#5)) := by
  simp (config := {decide := true}) [tick,CPU.write,CPU.put,CPU.reg]

def copies (s : CPU) : Nat → CPU
  | 0 => s
  | n+1 => tick (copies s n)

theorem advance (s : CPU) (n : Nat) (count : s.reg 7#5 = 4#64) (le : n ≤ 4) :
    let u := copies s n
    u.pc = s.pc + (if n = 4 then 18#64 else 0#64) ∧
    u.reg 29#5 = s.reg 29#5 + BitVec.ofNat 64 (8*n) ∧ u.reg 30#5 = s.reg 30#5 + BitVec.ofNat 64 (8*n) ∧
    u.reg 2#5 = s.reg 2#5 := by
  interval_cases n <;> simp (config := {decide := true}) [copies,tick_fields,count,BitVec.add_assoc]

theorem written (s : CPU) :
    (copies s 4).mem = copiedMemory 4 s.mem (s.reg 29#5) (s.reg 30#5) := by
  simp (config := {decide := true}) [copies,tick_fields,copiedMemory,BitVec.add_assoc]

#print axioms step
#print axioms tick_fields
#print axioms advance
#print axioms written
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed
