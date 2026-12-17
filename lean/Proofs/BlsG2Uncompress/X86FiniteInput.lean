import Proofs.BlsG2Uncompress.X86HeaderBranches
import Proofs.BlsG2Uncompress.ARMBytes
import Proofs.BlsG1Neg.X86CopyMemory
import Proofs.Poly1305.X86AeadCode

namespace Crypto.BlsG2Uncompress.X86_64

open X86
open Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Neg.X86_64 (copySequence copy_sequence copied_words_memory)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect execute_append)

def encodingCopy : List Instr := [leaWord .rcx .rbx 0 3, leaWord .rdx .rsp 288 8] ++ copySequence 12

def clearFlags : Instr := ⟨.bin .and .b (.mem (fromReg .rsp 288)) (.imm 0x1f), 8⟩

theorem encoding_code (adx : Bool) : ((code adx).drop 115).take 50 = encodingCopy ∧
    instructionAt adx 0x269 = some clearFlags := by
  cases adx <;> decide +kernel

def maskedArea (s : Cpu) : Val := s.regs.get .rsp + 288#64

structure EncodingCopied (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 179#64
  memory : byteView t.mem = BlsFp12Conjugate.copyWords (byteView s.mem) (maskedArea s) (s.regs.get .rbx) 12
  stack : t.regs.get .rsp = s.regs.get .rsp
  input : t.regs.get .rbx = s.regs.get .rbx
  output : t.regs.get .rbp = s.regs.get .rbp
  header : t.regs.get .r12 = s.regs.get .r12
  live : t.ms = none

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem copy_encoding (s : Cpu) (live : s.ms = none)
    (readable : (copyRegion (s.regs.get .rbx) 12).Valid)
    (writable : (copyRegion (maskedArea s) 12).Valid)
    (separate : (copyRegion (s.regs.get .rbx) 12).Disjoint (copyRegion (maskedArea s) 12)) :
    EncodingCopied s (execute encodingCopy s) := by
  let setup := execute [leaWord .rcx .rbx 0 3, leaWord .rdx .rsp 288 8] s
  have args : setup = { s with
      regs := (s.regs.set .rcx (s.regs.get .rbx)).set .rdx (maskedArea s),
      rip := s.rip + 11#64 } := by
    simp only [setup, execute, List.foldl_cons, List.foldl_nil]
    rw [lea_word_effect _ _ _ _ _ live, lea_word_effect _ _ _ _ _ (by exact live)]
    simp (config := {decide := true}) [maskedArea, Regs.get_set_ne, BitVec.add_assoc]
  have facts := copy_sequence 12 setup (by rw [args]; exact live)
  have src : setup.regs.get .rcx = s.regs.get .rbx := by rw [args]; simp
  have dst : setup.regs.get .rdx = maskedArea s := by rw [args]; simp
  rw [encodingCopy, execute_append]
  change EncodingCopied s (execute (copySequence 12) setup)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, facts.live⟩
  · rw [facts.pc, args, BitVec.add_assoc]
    rfl
  · rw [facts.memory, src, dst, show setup.mem = s.mem by rw [args]]
    exact copied_words_memory 12 s.mem _ _ readable writable separate
  · rw [facts.kept .rsp (by decide) (by decide) (by decide), args]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · rw [facts.kept .rbx (by decide) (by decide) (by decide), args]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · rw [facts.kept .rbp (by decide) (by decide) (by decide), args]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · rw [facts.kept .r12 (by decide) (by decide) (by decide), args]
    simp (config := {decide := true}) [Regs.get_set_ne]

theorem clear_effect (s : Cpu) (live : s.ms = none) :
    let out := step clearFlags s
    out.rip = s.rip + 8#64 ∧ out.regs = s.regs ∧ out.ms = none ∧
      out.mem = s.mem.writeSize .b (maskedArea s) ((s.mem.readSize .b (maskedArea s)) &&& 31#64) := by
  simp [clearFlags, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.setFlags,
    Cpu.undefBit, Ea.addr, Ea.offset, fromReg, Value.trunc, Size.mask, Oracle.draw, maskedArea,
    BitVec.and_assoc,
    show (31#64 &&& 255#64) = 31#64 from rfl]


/-- The x86 byte copy and flag mask prepare exactly the EthLib parser input. -/
theorem masked_encoding (s : Cpu) (live : s.ms = none)
    (readable : (copyRegion (s.regs.get .rbx) 12).Valid)
    (writable : (copyRegion (maskedArea s) 12).Valid)
    (separate : (copyRegion (s.regs.get .rbx) 12).Disjoint (copyRegion (maskedArea s) 12)) :
    readMemoryBytes (byteView (step clearFlags (execute encodingCopy s)).mem) (maskedArea s) =
      masked (readMemoryBytes (byteView s.mem) (s.regs.get .rbx)) := by
  let t := execute encodingCopy s
  have copied := copy_encoding s live readable writable separate
  have cleared := clear_effect t copied.live
  have address : maskedArea t = maskedArea s := by simp [maskedArea, t, copied.stack]
  have write_view (m : Mem) (p v : Val) :
      byteView (m.writeSize .b p v) = (byteView m).write8 p (v.setWidth 8) := by
    simp [Mem.writeSize, Mem.writeN, Size.bytes, Crypto.X86_64.byteView_write]
  have read_byte (m : Mem) (p : Val) : m.readSize .b p = (m.read p).zeroExtend 64 := by
    simp [Mem.readSize, Mem.readN, Size.bytes]
  change readMemoryBytes (byteView (step clearFlags t).mem) (maskedArea s) = _
  rw [cleared.2.2.2, address, write_view, read_byte]
  have value (b : BitVec 8) : (b.zeroExtend 64 &&& 31#64).setWidth 8 = b &&& 31#8 := by bv_kernel
  rw [value, ← Crypto.X86_64.byteView_read, copied.memory]
  exact Crypto.BlsG2Uncompress.ARM64.masked_input _ _ _

#print axioms encoding_code
#print axioms copy_encoding
#print axioms clear_effect
#print axioms masked_encoding

end Crypto.BlsG2Uncompress.X86_64
