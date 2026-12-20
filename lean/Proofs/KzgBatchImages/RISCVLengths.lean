import Proofs.KzgBatchImages.Counts
import Proofs.BlsXmd.RISCVProgram
import Proofs.AES128CTR.RISCV64Code
import Proofs.Poly1305.RISCV64TraceFlow

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3600000

namespace Crypto.Kzg.BatchImages.RISCV64.Lengths
open Crypto.RISCV64 (CPU Reg Instruction Width Branch)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsXmd.RISCV64 (ld li br ins lift)
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.Keccak256 (byteLength)

structure Site where
  index : Nat
  offset : Nat
  ptr : Reg
  n : Reg

def site : CountField → Site
  | .blobCommitments => ⟨23, 56, 12, 23⟩
  | .blobProofs => ⟨25, 64, 13, 23⟩
  | .cells => ⟨27, 64, 20, 24⟩
  | .cellProofs => ⟨29, 72, 21, 24⟩
  | .indices => ⟨31, 80, 19, 24⟩
  | .receivedCells => ⟨27, 64, 19, 23⟩

def failure : Wrapper → Nat × Nat
  | .blob => (430, 1308)
  | .cell => (467, 1370)
  | .recover => (390, 1166)

def bad (k : CountField) := BitVec.ofNat 64 ((failure k.wrapper).2 - (site k).offset)
def nextPC (_k : CountField) : BitVec 64 := 8

def ops (k : CountField) : List Op :=
  [ld 5 (site k).ptr 16, br .ne 5 (site k).n (bad k - 4)]

def report : Op := li 10 15

def bytes : Wrapper → List (Array UInt8)
  | .blob => Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions
  | .cell => Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions
  | .recover => Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions

def matchesImage (code : List (Array UInt8)) (k : CountField) : Prop :=
  let f := failure k.wrapper
  byteLength (code.take (site k).index) = (site k).offset ∧
  ((code.drop (site k).index).take 2).mapM decodeChunk =
    some ((ops k).map Crypto.AES128CTR.RISCV64.Op.core) ∧
  byteLength (code.take f.1) = f.2 ∧
  ((code.drop f.1).take 1).mapM decodeChunk = some [Crypto.AES128CTR.RISCV64.Op.core report]

theorem linked (k : CountField) : matchesImage (bytes k.wrapper) k := by
  cases k <;> unfold matchesImage <;> decide +kernel

def value (s : CPU) (k : CountField) := s.mem.read64 (s.reg (site k).ptr + 16)
def n (s : CPU) (k : CountField) := s.reg (site k).n

theorem effect (s : CPU) (k : CountField) :
    execute (ops k) s =
      {s.put 5 (value s k) with pc := s.pc + if value s k = n s k then nextPC k else bad k} := by
  cases k <;> simp (config := {decide := true}) [execute,ops,site,value,n,ld,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Width.load,BitVec.add_assoc,Branch.taken,CPU.reg,CPU.put,
    CountField.wrapper,bad,nextPC,failure]
  all_goals split <;> simp_all [CPU.advance,BitVec.add_assoc]

private theorem report_value (s : CPU) : (report.step s).reg 10 = 15 := by
  simp (config := {decide := true}) [report,li,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, CPU.advance, CPU.put, CPU.reg]

theorem branch (s : CPU) (k : CountField) :
    let t := execute (ops k) s
    t.pc = s.pc + (if value s k = n s k then nextPC k else bad k) ∧
    t.mem = s.mem := by
  dsimp only
  rw [effect s k]
  exact ⟨rfl,rfl⟩

theorem mismatch (s : CPU) (k : CountField) (v : k.Request) (base : BitVec 64)
    (pc : s.pc = base + BitVec.ofNat 64 (site k).offset)
    (space : k.Enough v) (actual : (value s k).toNat = k.observed v)
    (expected : (n s k).toNat = k.expected v) (diff : k.observed v ≠ k.expected v) :
    let t := execute (ops k) s
    t.pc = base + BitVec.ofNat 64 (failure k.wrapper).2 ∧
    k.Rejects v ((report.step t).reg 10) ∧ (report.step t).mem = s.mem := by
  have ne : value s k ≠ n s k := fun eq => diff (actual.symm.trans ((congrArg BitVec.toNat eq).trans expected))
  obtain ⟨pos,mem⟩ := branch s k
  rw [if_neg ne, pc, BitVec.add_assoc] at pos
  have landing : BitVec.ofNat 64 (site k).offset + bad k = BitVec.ofNat 64 (failure k.wrapper).2 := by
    cases k <;> rfl
  rw [landing] at pos
  dsimp only
  rw [report_value]
  exact ⟨pos,k.unequal v space diff,mem⟩

open Crypto.Poly1305.RISCV64 (observations)

theorem events (s : CPU) (k : CountField) :
    observations (ops k) s = [[.fetch s.pc 4,.read (s.reg (site k).ptr + 16) .double],
      [.fetch (s.pc + 4) 4]] := by
  simp (config := {decide := true}) [observations,ops,ld,br,ins,lift,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step]
  exact ⟨rfl,rfl⟩

theorem same_trace (s t : CPU) (k : CountField)
    (pc : s.pc = t.pc) (ptr : s.reg (site k).ptr = t.reg (site k).ptr) :
    observations (ops k) s = observations (ops k) t := by
  rw [events s k, events t k, pc, ptr]

#print axioms events
#print axioms same_trace
#print axioms linked
#print axioms effect
#print axioms branch
#print axioms mismatch
end Crypto.Kzg.BatchImages.RISCV64.Lengths
