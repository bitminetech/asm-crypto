import Proofs.KzgBatchImages.RISCVLengths

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Range
open Crypto.Keccak256 (byteLength)
open Crypto.KzgRecoverCellsAndKzgProofs.Image
open Crypto.Kzg.BatchResult (required)
open Crypto.RISCV64 (CPU Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsXmd.RISCV64 (li br ins lift)
open Crypto.AES128CTR.RISCV64 (decodeChunk)

def low : List Op := [li 5 64 4, br .ltu 23 5 1122]
def high : List Op := [li 5 128 4, br .ltu 5 23 1146]
def status (lo : Bool) : Op := li 10 (if lo then 19 else 20)
def count (s : CPU) := (s.reg 23).toNat

theorem low_effect (s : CPU) :
    let t := execute low s
    t.pc = s.pc + (if count s < 64 then 1126#64 else 8#64) ∧ count t = count s ∧ t.mem = s.mem := by
  simp (config := {decide := true}) [low,count,execute,li,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.reg,CPU.put,CPU.advance,Branch.taken,BitVec.ult,BitVec.add_assoc]
  split <;> simp_all

theorem high_effect (s : CPU) :
    let t := execute high s
    t.pc = s.pc + (if 128 < count s then 1150#64 else 8#64) ∧ t.mem = s.mem := by
  simp (config := {decide := true}) [high,count,execute,li,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.reg,CPU.put,CPU.advance,Branch.taken,BitVec.ult,BitVec.add_assoc]
  split <;> simp_all

def emit (s : CPU) (lo : Bool) := (status lo).step s

theorem emitted (s : CPU) (lo : Bool) :
    (emit s lo).reg 10 = (if lo then 19 else 20) ∧ (emit s lo).mem = s.mem := by
  simp (config := {decide := true}) [emit,status,li,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.reg,CPU.put,CPU.advance]

def layout (code : List (Array UInt8)) : Prop :=
  byteLength (code.take 29) = 72 ∧ byteLength (code.take 31) = 80 ∧
  ((code.drop 29).take 4).mapM decodeChunk = some ((low ++ high).map Crypto.AES128CTR.RISCV64.Op.core) ∧
  byteLength (code.take 406) = 1198 ∧ byteLength (code.take 422) = 1230 ∧
  ((code.drop 406).take 1).mapM decodeChunk = some [Crypto.AES128CTR.RISCV64.Op.core (status true)] ∧
  ((code.drop 422).take 1).mapM decodeChunk = some [Crypto.AES128CTR.RISCV64.Op.core (status false)]

theorem linked : layout riscvInstructions := by
  unfold layout
  decide +kernel

/-- The second comparison executes only on the fall-through edge. -/
def run (s : CPU) :=
  let t := execute low s
  if t.pc = s.pc + 8#64 then execute high t else t

theorem run_effect (s : CPU) (base : BitVec 64) (start : s.pc = base + 72#64) :
    let t := run s
    t.pc = base + (if count s < 64 then 1198#64 else if 128 < count s then 1230#64 else 88#64) ∧
    t.mem = s.mem := by
  let u := execute low s
  obtain ⟨pc,n,mem⟩ := low_effect s
  change u.pc = _ at pc
  change (if u.pc = s.pc + 8#64 then execute high u else u).pc = _ ∧ _
  by_cases small : count s < 64
  · rw [if_pos small] at pc
    have jump : u.pc ≠ s.pc + 8#64 := by rw [pc]; bv_omega
    simp only [run, show execute low s = u by rfl, if_neg jump, if_pos small]
    rw [pc, start, BitVec.add_assoc]
    exact ⟨rfl,mem⟩
  · rw [if_neg small] at pc
    obtain ⟨pc',mem'⟩ := high_effect u
    simp only [run, show execute low s = u by rfl, if_pos pc, if_neg small]
    rw [pc', pc, start, n, BitVec.add_assoc, BitVec.add_assoc]
    refine ⟨?_,mem'.trans mem⟩
    split <;> rfl

theorem rejected (s : CPU) (base : BitVec 64) (start : s.pc = base + 72#64)
    (v : Input) (space : required 0 ≤ v.capacity)
    (same : v.cells.size = v.indices.length) (indices : count s = v.indices.length)
    (invalid : v.indices.length < 64 ∨ 128 < v.indices.length) :
    let t := run s
    let out := emit t (decide (t.pc = base + 1198#64))
    (t.pc = base + 1198#64 ∨ t.pc = base + 1230#64) ∧
    reference v = (out.reg 10, none) ∧ out.mem = s.mem := by
  obtain ⟨pc,mem⟩ := run_effect s base start
  rw [indices] at pc
  have distinct : base + 1230#64 ≠ base + 1198#64 := by bv_omega
  obtain ⟨rc,untouched⟩ := emitted (run s) (decide ((run s).pc = base + 1198#64))
  dsimp only
  rw [untouched,rc,pc,count_error v space same invalid]
  by_cases short : v.indices.length < 64
  · simp [short,mem]
  · simp [short,invalid.resolve_left short,distinct,mem]

#print axioms run_effect
#print axioms rejected
#print axioms linked
#print axioms low_effect
#print axioms high_effect
#print axioms emitted
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Range
