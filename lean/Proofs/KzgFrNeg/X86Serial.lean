import Proofs.KzgFrNeg.X86Arithmetic
import Proofs.X86_64.Memory64
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.KzgFrNeg.X86_64

open X86
open Crypto.X25519.Add (Word)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (saveWord step_mov)
open Crypto.X86_64 (byteView byteView_write64)

def body : List Instr := testZero ++ loadConstants ++ difference ++ mask ++ stores ++ [clearStatus]

private theorem execute_append (front back : List Instr) (s : Cpu) :
    execute (front ++ back) s = execute back (execute front s) := by
  simp [execute, List.foldl_append]

def nthWord (w : Words) : Nat → Word
  | 0 => w.low
  | 1 => w.midLow
  | 2 => w.midHigh
  | _ => w.high

def writeWords (m : Arm64.Memory) (base : Word) (w : Words) : Arm64.Memory :=
  Crypto.HMACSHA256.ARM64.writeWords m base (nthWord w) 4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8500000 in
theorem stores_effect (s : Cpu) (live : s.ms = none) :
    let out := execute stores s
    byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rsi) (outputWords s) ∧
      out.ms = none := by
  simp (config := {decide := true}) [stores, execute, saveWord, step_mov, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip, Ea.addr, Ea.offset,
    Crypto.ChaCha20.X86_64.fromReg, BitVec.add_assoc, writeWords, Crypto.HMACSHA256.ARM64.writeWords,
    nthWord, outputWords, byteView_write64]

private theorem execute_one (i : Instr) (s : Cpu) : execute [i] s = step i s := rfl

private theorem memoryWords_eq {s t : Cpu} (h : s.mem = t.mem) (p : Word) :
    memoryWords s p = memoryWords t p := by simp only [memoryWords, h]

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem body_serial (s : Cpu) (live : s.ms = none)
    (constant : memoryWords s (s.rip + BitVec.ofNat 64 x86ModulusOffset) = modulusWords)
    (valid : (memoryWords s (s.regs.get .rdi)).value < modulus) :
    let input := memoryWords s (s.regs.get .rdi)
    let answer := negateWords input
    let out := execute body s
    byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rsi) answer ∧
      out.ms = none ∧ Result input.bytes answer.bytes ∧ out.regs.get .rax = 0 := by
  let tested := execute testZero s
  let loaded := execute loadConstants tested
  let subtracted := execute difference loaded
  let masked := execute mask subtracted
  obtain ⟨flag, dst₀, src₀, mem₀, live₀, pc⟩ := testZero_effect s live
  obtain ⟨loadedConst, dst₁, src₁, mask₁, mem₁, live₁⟩ := loadConstants_effect tested live₀
  obtain ⟨subtractedWords, dst₂, mask₂, mem₂, live₂⟩ := difference_effect loaded live₁
  obtain ⟨maskedWords, dst₃, mem₃, live₃⟩ := mask_effect subtracted live₂
  obtain ⟨written, live₄⟩ := stores_effect masked live₃
  have constAddress : tested.rip + BitVec.ofNat 64 (x86ModulusOffset - 21) =
      s.rip + BitVec.ofNat 64 x86ModulusOffset := by
    change tested.rip = s.rip + 21 at pc
    rw [pc, BitVec.add_assoc]
    rfl
  have pWords : outputWords loaded = modulusWords := by
    rw [loadedConst, constAddress, memoryWords_eq mem₀]
    exact constant
  have input : memoryWords loaded (loaded.regs.get .rdi) = memoryWords s (s.regs.get .rdi) := by
    rw [src₁, src₀, memoryWords_eq (mem₁.trans mem₀)]
  have answer : outputWords masked = negateWords (memoryWords s (s.regs.get .rdi)) := by
    rw [maskedWords, subtractedWords, pWords, input, mask₂, mask₁, flag, negateWords]
  simp only [body, List.append_assoc, execute_append]
  rw [execute_one]
  have finish (cpu : Cpu) (live : cpu.ms = none) :
      (step clearStatus cpu).mem = cpu.mem ∧ (step clearStatus cpu).ms = none ∧
        (step clearStatus cpu).regs.get .rax = 0 := by
    simp (config := {decide := true}) [clearStatus, step, Cpu.stopped, live,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Cpu.setFlags, Cpu.undefBit, Regs.get_set_same, Value.writeView, Value.trunc]
  obtain ⟨keep, running, status⟩ := finish (execute stores masked) live₄
  refine ⟨?_, running, negateWords_reference _ valid, status⟩
  rw [keep, written, mem₃, mem₂, mem₁, mem₀, dst₃, dst₂, dst₁, dst₀, answer]

end Crypto.KzgFrNeg.X86_64
