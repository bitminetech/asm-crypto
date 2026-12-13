import Proofs.KzgValidateG1.RISCVLinkedHalfword
import Proofs.KzgValidateG1.Reference
import Proofs.BlsG1Uncompress.ARMInfinityBytes

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

namespace Crypto.KzgValidateG1.RISCV64

open Crypto.KzgValidateG1.Image (riscvInstructions)
open Crypto.RISCV64 (Addr Reg CPU reg_zero)
open Crypto.BlsG1Uncompress.ARM64 (readMemoryBytes tailValue tail_value_eq)

def scalar (op : Crypto.RISCV64.Op) (bytes : Nat := 4) : Operation :=
  .baseline (.core (.core (.core (.scalar ⟨op, bytes⟩))))

def Operation.step : Operation → CPU → CPU
  | .baseline op, s => op.step s
  | .loadUnsignedHalf dst src off, s => (s.advance 4).put dst ((s.mem.read16 (s.reg src + off)).zeroExtend 64)

def run (ops : List Operation) : CPU → CPU := fun s => ops.foldl (fun c op => op.step c) s

def header : List Operation := [scalar (.load .byte 5 9 0), scalar (.addi 6 0 192), scalar (.branch .ne 5 6 188)]

def orTail : Operation := scalar (.or 5 5 6)

def tail : List Operation :=
  [scalar (.load .byte 5 9 1), .loadUnsignedHalf 6 9 2, orTail,
    .baseline (.loadUnsignedWord 6 9 4), orTail] ++
    ([8,16,24,32,40] : List Addr).flatMap fun off => [scalar (.load .double 6 9 off), orTail]

def tailBranch : Operation := scalar (.branch .ne 5 0 124)

theorem scan_shape :
    (riscvInstructions.drop 16 |>.take 3 |>.map decodeChunk) = header.map some ∧
    (riscvInstructions.drop 19 |>.take 15 |>.map decodeChunk) = tail.map some ∧
    (riscvInstructions[34]!.size, decodeChunk riscvInstructions[34]!) = (4, some tailBranch) := by
  decide +kernel

structure ScanFrame (s t : CPU) : Prop where
  input : t.reg 9#5 = s.reg 9#5
  output : t.reg 18#5 = s.reg 18#5
  stack : t.reg 2#5 = s.reg 2#5
  globalPointer : t.reg 3#5 = s.reg 3#5
  threadPointer : t.reg 4#5 = s.reg 4#5
  memory : t.mem = s.mem

theorem headerEffect (s : CPU) :
    ScanFrame s (run header s) ∧ (run header s).pc =
      s.pc + (if s.mem.read8 (s.reg 9#5) = 192#8 then 12#64 else 196#64) := by
  have x0 (q : CPU) : q.reg 0 = 0 := reg_zero q
  simp (config := {decide := true}) only [header, run, List.foldl_cons, List.foldl_nil, scalar,
    Operation.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken, x0]
  unfold CPU.advance CPU.put CPU.reg
  simp
  have byte (b : BitVec 8) : b.setWidth 64 = 192#64 ↔ b = 192 := by
    constructor
    · intro h
      have narrow := congrArg (fun x : BitVec 64 => x.setWidth 8) h
      simpa [BitVec.setWidth_setWidth_of_le b (by decide : 8 ≤ 64)] using narrow
    · intro h
      subst b
      rfl
  split <;> constructor
  · constructor <;> simp [CPU.reg]
  · simp_all [BitVec.add_assoc, byte]
  · constructor <;> simp [CPU.reg]
  · simp_all [BitVec.add_assoc, byte]

theorem tailEffect (s : CPU) :
    ScanFrame s (run tail s) ∧ (run tail s).reg 5#5 = tailValue s.mem (s.reg 9#5) ∧
      (run tail s).pc = s.pc + 60#64 := by
  simp (config := {decide := true}) only [tail, run, List.flatMap_cons, List.flatMap_nil, List.cons_append,
    List.nil_append, List.foldl_cons, List.foldl_nil, scalar, orTail, Operation.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load]
  unfold CPU.advance CPU.put CPU.reg
  simp [tailValue, BitVec.add_assoc, BitVec.or_assoc]
  constructor
  · constructor <;> simp [CPU.reg]
  · ac_rfl

theorem tailBranchEffect (s : CPU) :
    ScanFrame s (tailBranch.step s) ∧ (tailBranch.step s).pc =
      s.pc + (if s.reg 5#5 = 0 then 4#64 else 124#64) := by
  simp only [tailBranch, scalar, Operation.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Branch.taken, reg_zero]
  split <;> rename_i h
  · have hn : s.reg 5#5 ≠ 0 := by simpa [BEq.beq] using h
    rw [if_neg hn]
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl⟩
  · have hz : s.reg 5#5 = 0 := by simpa [BEq.beq] using h
    rw [if_pos hz]
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl⟩

theorem isInfinity_memory (s : CPU) :
    isInfinity (readMemoryBytes s.mem (s.reg 9#5)) ↔
      s.mem.read8 (s.reg 9#5) = 192 ∧ tailValue s.mem (s.reg 9#5) = 0 := by
  rw [tail_value_eq]
  unfold isInfinity
  apply and_congr_left'
  simp [readMemoryBytes, ← UInt8.toBitVec_inj]

#print axioms scan_shape
#print axioms headerEffect
#print axioms tailEffect
#print axioms tailBranchEffect
#print axioms isInfinity_memory

end Crypto.KzgValidateG1.RISCV64
