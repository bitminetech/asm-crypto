import Proofs.BlsG1Uncompress.X86Layout
import Proofs.Poly1305.X86AeadCode

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.X86_64
open X86
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)
open Crypto.ChaCha20.X86_64 (execute)

/-- The parser receives distinct source and result stack slots. -/
def standardParserArgs : List Instr :=
  [leaWord .rdi .rsp 144 8, leaWord .rsi .rsp 0 4]

/-- Multiplication writes each result into a slot distinct from its inputs. -/
def standardSquareArgs : List Instr :=
  [leaWord .rdi .rsp 0 4, leaWord .rsi .rsp 0 4, leaWord .rdx .rsp 144 8]

def standardCubeArgs : List Instr :=
  [leaWord .rdi .rsp 144 8, leaWord .rsi .rsp 0 4, leaWord .rdx .rsp 48 8]

def standardFour : Instr :=
  ⟨.lea .q .rsi {ripRel := true, disp := BitVec.ofNat 64 (x86FourDelta - 0x1ce - 7)}, 7⟩

def standardAddArgs : List Instr :=
  [leaWord .rdi .rsp 48 8, standardFour, leaWord .rdx .rsp 144 8]

theorem standard_add_args_code : (code.drop 111).take 3 = standardAddArgs := by decide +kernel

def standardSqrtArgs : List Instr :=
  [leaWord .rdi .rsp 144 8, leaWord .rsi .rsp 48 5]

def standardSignArgs : List Instr :=
  [leaWord .rdi .rsp 48 5, leaWord .rsi .rsp 192 8]

theorem standard_sqrt_args_code : (code.drop 115).take 2 = standardSqrtArgs := by decide +kernel
theorem standard_sign_args_code : (code.drop 120).take 2 = standardSignArgs := by decide +kernel

theorem standard_parser_args_code : (code.drop 98).take 2 = standardParserArgs := by decide +kernel
theorem standard_square_args_code : (code.drop 103).take 3 = standardSquareArgs := by decide +kernel
theorem standard_cube_args_code : (code.drop 107).take 3 = standardCubeArgs := by decide +kernel

theorem standard_four_effect (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + 0x1ce#64) :
    let out := step standardFour s
    out.regs.get .rsi = base + BitVec.ofNat 64 x86FourDelta ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.mem = s.mem ∧ out.ms = none ∧
      out.rip = s.rip + 7#64 := by
  simp (config := {decide := true}) [standardFour, step, Cpu.stopped, live,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Cpu.getReg, Regs.get_set_ne, Regs.get_set_same]
  have literal : 0x1ce#64 + (7#64 + BitVec.ofNat 64 (x86FourDelta - 0x1ce - 7)) =
      BitVec.ofNat 64 x86FourDelta := by decide +kernel
  simpa only [pc, BitVec.add_assoc, literal]

structure ParserPrepared (s t : Cpu) : Prop where
  source : t.regs.get .rdi = s.regs.get .rsp + 144#64
  result : t.regs.get .rsi = s.regs.get .rsp
  stack : t.regs.get .rsp = s.regs.get .rsp
  input : t.regs.get .rbx = s.regs.get .rbx
  output : t.regs.get .rbp = s.regs.get .rbp
  header : t.regs.get .r12 = s.regs.get .r12
  memory : t.mem = s.mem
  live : t.ms = none
  pc : t.rip = s.rip + 12#64

theorem standard_parser_prepared (s : Cpu) (live : s.ms = none) :
    ParserPrepared s (execute standardParserArgs s) := by
  simp only [standardParserArgs, execute, List.foldl_cons, List.foldl_nil]
  rw [lea_word_effect _ _ _ _ _ live, lea_word_effect _ _ _ _ _ (by exact live)]
  constructor <;> simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, live]

structure ProductPrepared (s t : Cpu) (left right output length : Val) : Prop where
  left : t.regs.get .rdi = s.regs.get .rsp + left
  right : t.regs.get .rsi = s.regs.get .rsp + right
  output : t.regs.get .rdx = s.regs.get .rsp + output
  rbp : t.regs.get .rbp = s.regs.get .rbp
  r12 : t.regs.get .r12 = s.regs.get .r12
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  live : t.ms = none
  pc : t.rip = s.rip + length

theorem standard_square_prepared (s : Cpu) (live : s.ms = none) :
    ProductPrepared s (execute standardSquareArgs s) 0 0 144 16 := by
  simp only [standardSquareArgs, execute, List.foldl_cons, List.foldl_nil]
  rw [lea_word_effect _ _ _ _ _ live]
  rw [lea_word_effect _ _ _ _ _ (by simp [X86.step, Cpu.stopped, live, leaWord, Cpu.setReg, Cpu.setRip, Crypto.ChaCha20.X86_64.fromReg])]
  rw [lea_word_effect _ _ _ _ _ (by simp [X86.step, Cpu.stopped, live, leaWord, Cpu.setReg, Cpu.setRip, Crypto.ChaCha20.X86_64.fromReg])]
  constructor <;> simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, live]

theorem standard_cube_prepared (s : Cpu) (live : s.ms = none) :
    ProductPrepared s (execute standardCubeArgs s) 144 0 48 20 := by
  simp only [standardCubeArgs, execute, List.foldl_cons, List.foldl_nil]
  rw [lea_word_effect _ _ _ _ _ live]
  rw [lea_word_effect _ _ _ _ _ (by simp [X86.step, Cpu.stopped, live, leaWord, Cpu.setReg, Cpu.setRip, Crypto.ChaCha20.X86_64.fromReg])]
  rw [lea_word_effect _ _ _ _ _ (by simp [X86.step, Cpu.stopped, live, leaWord, Cpu.setReg, Cpu.setRip, Crypto.ChaCha20.X86_64.fromReg])]
  constructor <;> simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, live]

end Crypto.BlsG1Uncompress.X86_64
