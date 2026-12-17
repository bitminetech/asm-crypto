import Proofs.BlsG2Uncompress.X86ParserSetup
import Proofs.BlsG1Neg.X86CopyMemory
import Proofs.BlsG2Uncompress.OutputBytes

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG2Uncompress.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Neg.X86_64 (copySequence copy_sequence copied_words_memory)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect execute_append)

def outputCopy : List Instr := [leaWord .rcx .rsp 0 4, leaWord .rdx .rbp 0 4] ++ copySequence 36

theorem output_copy_code (adx : Bool) : ((code adx).drop 223).take 146 = outputCopy := by
  cases adx <;> decide +kernel

structure OutputCopied (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 512#64
  memory : byteView t.mem = BlsFp12Conjugate.copyWords (byteView s.mem) (s.regs.get .rbp) (s.regs.get .rsp) 36
  stack : t.regs.get .rsp = s.regs.get .rsp
  input : t.regs.get .rbx = s.regs.get .rbx
  output : t.regs.get .rbp = s.regs.get .rbp
  header : t.regs.get .r12 = s.regs.get .r12
  live : t.ms = none

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem copy_output (s : Cpu) (live : s.ms = none)
    (readable : (copyRegion (s.regs.get .rsp) 36).Valid)
    (writable : (copyRegion (s.regs.get .rbp) 36).Valid)
    (separate : (copyRegion (s.regs.get .rsp) 36).Disjoint (copyRegion (s.regs.get .rbp) 36)) :
    OutputCopied s (execute outputCopy s) := by
  let setup := execute [leaWord .rcx .rsp 0 4, leaWord .rdx .rbp 0 4] s
  have args : setup = { s with
      regs := (s.regs.set .rcx (s.regs.get .rsp)).set .rdx (s.regs.get .rbp),
      rip := s.rip + 8#64 } := by
    simp only [setup, execute, List.foldl_cons, List.foldl_nil]
    rw [lea_word_effect _ _ _ _ _ live, lea_word_effect _ _ _ _ _ (by exact live)]
    simp (config := {decide := true}) [Regs.get_set_ne, BitVec.add_assoc]
  have facts := copy_sequence 36 setup (by rw [args]; exact live)
  have src : setup.regs.get .rcx = s.regs.get .rsp := by rw [args]; simp
  have dst : setup.regs.get .rdx = s.regs.get .rbp := by rw [args]; simp
  rw [outputCopy, execute_append]
  change OutputCopied s (execute (copySequence 36) setup)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, facts.live⟩
  · rw [facts.pc, args, BitVec.add_assoc]
    rfl
  · rw [facts.memory, src, dst, show setup.mem = s.mem by rw [args]]
    exact copied_words_memory 36 s.mem _ _ readable writable separate
  · rw [facts.kept .rsp (by decide) (by decide) (by decide), args]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · rw [facts.kept .rbx (by decide) (by decide) (by decide), args]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · rw [facts.kept .rbp (by decide) (by decide) (by decide), args]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · rw [facts.kept .r12 (by decide) (by decide) (by decide), args]
    simp (config := {decide := true}) [Regs.get_set_ne]

theorem output_coordinate (s : Cpu) (live : s.ms = none)
    (readable : (copyRegion (s.regs.get .rsp) 36).Valid)
    (writable : (copyRegion (s.regs.get .rbp) 36).Valid)
    (separate : (copyRegion (s.regs.get .rsp) 36).Disjoint (copyRegion (s.regs.get .rbp) 36))
    (coordinate : Fin 6) :
    (Crypto.BlsFpNeg.ARM64.readWords (byteView (execute outputCopy s).mem)
      (s.regs.get .rbp + BitVec.ofNat 64 (48 * coordinate.val))).bytes =
    (Crypto.BlsFpNeg.ARM64.readWords (byteView s.mem)
      (s.regs.get .rsp + BitVec.ofNat 64 (48 * coordinate.val))).bytes := by
  rw [(copy_output s live readable writable separate).memory]
  exact congrArg Crypto.BlsFpNeg.Words.bytes (Crypto.BlsG2Uncompress.copied_coordinates _ _ _ coordinate)

theorem output_outside (s : Cpu) (live : s.ms = none)
    (readable : (copyRegion (s.regs.get .rsp) 36).Valid)
    (writable : (copyRegion (s.regs.get .rbp) 36).Valid)
    (separate : (copyRegion (s.regs.get .rsp) 36).Disjoint (copyRegion (s.regs.get .rbp) 36))
    (p : Val) (outside : ¬(copyRegion (s.regs.get .rbp) 36).Contains p) :
    (byteView (execute outputCopy s).mem).cells p = (byteView s.mem).cells p := by
  rw [(copy_output s live readable writable separate).memory]
  apply Crypto.BlsFp12Conjugate.copied_outside
  · exact writable
  · exact outside

#print axioms output_copy_code
#print axioms copy_output
#print axioms output_coordinate
#print axioms output_outside

end Crypto.BlsG2Uncompress.X86_64
