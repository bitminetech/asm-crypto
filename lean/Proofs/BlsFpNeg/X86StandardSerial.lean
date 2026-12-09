import Proofs.BlsFpNeg.X86StandardArithmetic
import Proofs.X86_64.Memory64
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.BlsFpNeg.X86_64.Standard

open X86 Crypto.BlsFpNeg
open Crypto.X25519.Add (Word)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (saveWord step_mov)
open Crypto.X86_64 (byteView byteView_write64)

def body : List Instr := testZero ++ loadConstants ++ difference ++ mask ++ stores

private theorem execute_append (front back : List Instr) (s : Cpu) :
    execute (front ++ back) s = execute back (execute front s) := by
  simp [execute, List.foldl_append]

def nthWord (w : Words) (i : Nat) : Word :=
  match i with
  | 0 => w.w0
  | 1 => w.w1
  | 2 => w.w2
  | 3 => w.w3
  | 4 => w.w4
  | _ => w.w5

def writeWords (m : Arm64.Memory) (base : Word) (w : Words) : Arm64.Memory :=
  Crypto.HMACSHA256.ARM64.writeWords m base (nthWord w) 6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8500000 in
theorem stores_effect (s : Cpu) (live : s.ms = none) :
    let out := execute stores s
    byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rdi) (outputWords s) ∧
      out.ms = none := by
  simp (config := {decide := true}) [stores, execute, saveWord, step_mov, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip, Ea.addr, Ea.offset,
    Crypto.ChaCha20.X86_64.fromReg, BitVec.add_assoc, writeWords, Crypto.HMACSHA256.ARM64.writeWords,
    nthWord, outputWords, byteView_write64]

private theorem memoryWords_eq {s t : Cpu} (h : s.mem = t.mem) (p : Word) :
    memoryWords s p = memoryWords t p := by simp only [memoryWords, h]

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem body_serial (s : Cpu) (live : s.ms = none)
    (constant : memoryWords s (s.rip + BitVec.ofNat 64 x86ModulusOffset) = modulusWords)
    (valid : (memoryWords s (s.regs.get .rsi)).value < modulus) :
    let input := memoryWords s (s.regs.get .rsi)
    let answer := negateWords input
    let out := execute body s
    byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rdi) answer ∧
      out.ms = none ∧ Result input.bytes answer.bytes := by
  let tested := execute testZero s
  let loaded := execute loadConstants tested
  let subtracted := execute difference loaded
  let masked := execute mask subtracted
  obtain ⟨flag, dst₀, src₀, mem₀, live₀, pc⟩ := testZero_effect s live
  obtain ⟨loadedConst, dst₁, src₁, mask₁, mem₁, live₁⟩ := loadConstants_effect tested live₀
  obtain ⟨subtractedWords, dst₂, mask₂, mem₂, live₂⟩ := difference_effect loaded live₁
  obtain ⟨maskedWords, dst₃, mem₃, live₃⟩ := mask_effect subtracted live₂
  obtain ⟨written, live₄⟩ := stores_effect masked live₃
  have constAddress : tested.rip + BitVec.ofNat 64 (x86ModulusOffset - 29) =
      s.rip + BitVec.ofNat 64 x86ModulusOffset := by
    change tested.rip = s.rip + 29 at pc
    rw [pc, BitVec.add_assoc]
    rfl
  have pWords : outputWords loaded = modulusWords := by
    rw [loadedConst, constAddress, memoryWords_eq mem₀]
    exact constant
  have input : memoryWords loaded (loaded.regs.get .rsi) = memoryWords s (s.regs.get .rsi) := by
    rw [src₁, src₀, memoryWords_eq (mem₁.trans mem₀)]
  have answer : outputWords masked = negateWords (memoryWords s (s.regs.get .rsi)) := by
    rw [maskedWords, subtractedWords, pWords, input, mask₂, mask₁, flag, negateWords]
  simp only [body, List.append_assoc, execute_append]
  change byteView (execute stores masked).mem = _ ∧ _ ∧ _
  exact ⟨by rw [written, mem₃, mem₂, mem₁, mem₀, dst₃, dst₂, dst₁, dst₀, answer],
    live₄, negateWords_reference _ valid⟩

end Crypto.BlsFpNeg.X86_64.Standard
