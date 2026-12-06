import Proofs.AES128GCMAE.X86HashSetup
import Proofs.AES128GCMAE.ARMLengthEncoding
import Proofs.AES128GCMAE.X86ByteLayout

namespace Crypto.AES128GCMAE.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect move move_effect leaWord lea_word_effect saveWord save_word_effect)
open Crypto.X86_64 (byteView byteView_write64)
open AES128GHASH.X86_64 (reverseWord)
open Crypto.Reference (gcmLengths)

def bitLength : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 3#8), 4⟩
def lengthReverse : Instr := ⟨.bswap .q .rax, 3⟩
def lengthCount : Instr := ⟨.mov .q (.reg .rcx) (.imm 16#64), 7⟩

def lengthsCode : List Instr :=
  [loadWord .rax .r13 16#64 4, bitLength, lengthReverse, saveWord .rsp 784#64 .rax 8,
    move .rax .r15, bitLength, lengthReverse, saveWord .rsp 792#64 .rax 8,
    leaWord .rax .rsp 784#64 8, move .rdx .rax, lengthCount, leaWord .rdi .rsp 768#64 8, leaWord .rsi .rsp 704#64 8]

set_option maxRecDepth 10000 in
theorem x86_length_code : lengthArgs = lengthsCode := by decide +kernel

theorem reverse_length (s : Cpu) (live : s.ms = none) :
    step lengthReverse s = {s with regs := s.regs.set .rax (Arm64.rev64 (s.regs.get .rax)), rip := s.rip + 3#64} := by
  simp [lengthReverse, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg, Cpu.getReg, reverseWord]

theorem set_count (s : Cpu) (live : s.ms = none) :
    step lengthCount s = {s with regs := s.regs.set .rcx 16#64, rip := s.rip + 7#64} := by
  simp [lengthCount, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setRip, Cpu.setReg, Value.trunc_q, Value.writeView_q]

theorem shift_shape (s : Cpu) (live : s.ms = none) :
    step bitLength s =
      let word := s.regs.get .rax
      let value := word <<< (3 : Nat)
      let i := s.oracle.cursor
      { s with
        regs := s.regs.set .rax value
        rip := s.rip + 4#64
        flags := Flags.shiftFlags .shl .q word value 3 (s.oracle.bits i) (s.oracle.bits (i + 1))
          (s.oracle.bits (i + 2)) s.flags
        oracle := {s.oracle with cursor := i + 3} } := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp (config := {decide := true}) [bitLength, step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Flags.shiftCount, Value.writeView, Value.trunc, Size.mask,
    full, Nat.add_assoc]
  rfl

attribute [local irreducible] Mem.writeSize Mem.readSize

def lengthMemory (s : Cpu) : Mem :=
  let sp := s.regs.get .rsp
  let left := Arm64.rev64 (s.mem.readSize .q (s.regs.get .r13 + 16#64) <<< (3 : Nat))
  let right := Arm64.rev64 (s.regs.get .r15 <<< (3 : Nat))
  (s.mem.writeSize .q (sp + 784#64) left).writeSize .q (sp + 792#64) right

structure LengthArguments (s out : Cpu) : Prop where
  memory : out.mem = lengthMemory s
  live : out.ms = none
  pc : out.rip = s.rip + 71#64
  state : out.regs.get .rdi = s.regs.get .rsp + 768#64
  key : out.regs.get .rsi = s.regs.get .rsp + 704#64
  source : out.regs.get .rdx = s.regs.get .rsp + 784#64
  count : out.regs.get .rcx = 16#64
  kept : ∀ r : GPR, r ≠ .rax → r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → out.regs.get r = s.regs.get r

set_option maxRecDepth 11500 in
set_option maxHeartbeats 3500000 in
theorem length_arguments (s : Cpu) (live : s.ms = none) : LengthArguments s (execute lengthArgs s) := by
  rw [x86_length_code]
  simp only [execute, lengthsCode, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) only [load_word_effect, shift_shape, reverse_length, save_word_effect,
    move_effect, lea_word_effect, set_count, live, Regs.get_set_same, Regs.get_set_ne,
    BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro r a b c d e
  simp only [Regs.get_set_ne _ _ _ _ a.symm, Regs.get_set_ne _ _ _ _ b.symm, Regs.get_set_ne _ _ _ _ c.symm,
    Regs.get_set_ne _ _ _ _ d.symm, Regs.get_set_ne _ _ _ _ e.symm]

set_option maxRecDepth 9000 in
set_option maxHeartbeats 3500000 in
theorem length_block (s : Cpu) (a n : Nat) (left : s.mem.readSize .q (s.regs.get .r13 + 16#64) = BitVec.ofNat 64 a)
    (right : s.regs.get .r15 = BitVec.ofNat 64 n) :
    blockAt (lengthMemory s) (s.regs.get .rsp + 784#64) = gcmLengths a n := by
  rw [lengthMemory, left, right, ARM64.length_bits, ARM64.length_bits]
  change ARM64.blockAt (byteView _) (s.regs.get .rsp + 784#64) = _
  rw [byteView_write64, byteView_write64,
    show s.regs.get .rsp + 792#64 = (s.regs.get .rsp + 784#64) + 8#64 from by simp [BitVec.add_assoc]]
  exact ARM64.stored_lengths (byteView s.mem) (s.regs.get .rsp + 784#64) a n

end Crypto.AES128GCMAE.X86_64
