import Proofs.X25519Invert.RISCV64Fragments

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.X25519.Mul.RISCV64 (nthWord)

def savedRegs : List Reg := [1, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def saveRegister (i : Nat) (r : Reg) : Op :=
  scalar (.store .double r 2#5 (BitVec.ofNat 64 (64 + 8 * i))) 2

def restoreRegister (i : Nat) (r : Reg) : Op :=
  scalar (.load .double r 2#5 (BitVec.ofNat 64 (64 + 8 * i))) 2

def reserveFrame : Op := scalar (.addi 2#5 2#5 (-176#64)) 2

def save : List Op := reserveFrame :: savedRegs.zipIdx.map (fun (r, i) => saveRegister i r)

def loadInput (i : Nat) : List Op :=
  [scalar (.load .double 5#5 11#5 (BitVec.ofNat 64 (8 * i))) 4,
   scalar (.store .double 5#5 2#5 (BitVec.ofNat 64 (8 * i))) 2]

def initializeBody : List Op := [scalar (.add 9#5 0#5 10#5) 2] ++ (List.range 4).flatMap loadInput ++
  [scalar (.addi 5#5 0#5 1#64) 2, scalar (.store .double 5#5 2#5 32#64) 2,
   scalar (.store .double 0#5 2#5 40#64) 2, scalar (.store .double 0#5 2#5 48#64) 2,
   scalar (.store .double 0#5 2#5 56#64) 2, scalar (.addi 18#5 0#5 254#64) 4]

def copyResult (i : Nat) : List Op :=
  [scalar (.load .double 5#5 2#5 (BitVec.ofNat 64 (32 + 8 * i))) 2,
   scalar (.store .double 5#5 9#5 (BitVec.ofNat 64 (8 * i))) 4]

def finish : List Op := (List.range 4).flatMap copyResult

def restore : List Op := savedRegs.zipIdx.map (fun (r, i) => restoreRegister i r) ++
  [scalar (.addi 2#5 2#5 176#64) 2, scalar .ret 2]

set_option maxRecDepth 8192 in
theorem boundary_decodes : checkFragment .invert 0 save = true ∧ checkFragment .invert 0x1c initializeBody = true ∧
    checkFragment .invert 0x7e finish = true ∧ checkFragment .invert 0x96 restore = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem saved_effect (s : CPU) :
    let out := execute save s
    let sp := s.reg 2#5 - 176#64
    out.pc = s.pc + 28#64 ∧ out.reg 2#5 = sp ∧
    out.mem = writeWords s.mem (sp + 64#64) (fun i => s.reg savedRegs[i]!) 13 ∧
      (∀ r, r ≠ 2#5 → out.reg r = s.reg r) := by
  simp (config := {decide := true}) [save, reserveFrame, savedRegs, saveRegister, scalar, execute, Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.store, Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.reg, writeWords, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  intro r h
  have hn : r.toNat ≠ 2 := fun same => h (BitVec.eq_of_toNat_eq same)
  by_cases zero : r = 0#5 <;> simp [Vector.getElem_set, hn, Ne.symm hn, zero]

/-- Input loads during the copy observe the entry bytes. The memory identity
is derived from the caller's input/stack disjointness later. -/
def initializationInput (s : CPU) : Words := memoryWords s (s.reg 11#5)

def initializationWrites (s : CPU) : Arm64.Memory :=
  writeWords (writeWords s.mem (s.reg 2#5) (nthWord (initializationInput s)) 4)
    (s.reg 2#5 + 32#64) (nthWord ⟨1, 0, 0, 0⟩) 4

set_option maxRecDepth 8192 in
theorem finish_control (s : CPU) :
    let out := execute finish s
    out.pc = s.pc + 24#64 ∧ out.reg 2#5 = s.reg 2#5 := by
  have listed : finish = copyResult 0 ++ copyResult 1 ++ copyResult 2 ++ copyResult 3 := by decide +kernel
  simp (config := {decide := true}) [listed, copyResult, scalar, execute, Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.reg, BitVec.add_assoc]

end Crypto.X25519.Invert.RISCV64
