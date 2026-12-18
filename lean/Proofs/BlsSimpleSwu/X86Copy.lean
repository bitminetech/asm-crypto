import Proofs.BlsFp12Conjugate.CopyMemory
import Proofs.BlsSimpleSwu.X86CheckedFragments
import Proofs.BlsG1Neg.X86CopyMemory

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Crypto.BlsSimpleSwu.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Neg.X86_64 (copySequence copy_sequence copied_words_memory)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect execute_append)


def copyBlock (point : Bool) := if point then copyPoint else copyX
def words (point : Bool) : Nat := if point then 24 else 12
def copySource (point : Bool) (s : Cpu) := s.regs.get .rsp + (if point then 480#64 else 288#64)
def copyTarget (point : Bool) (s : Cpu) :=
  if point then s.regs.get .rbx else s.regs.get .rsp + 480#64
def copySetup (point : Bool) :=
  [leaWord .rcx .rsp (if point then 480 else 288) 8,
    if point then leaWord .rdx .rbx 0 3 else leaWord .rdx .rsp 480 8]

theorem copy_shape (point : Bool) :
    copyBlock point = copySetup point ++ copySequence (words point) := by
  cases point <;> decide +kernel

structure OutputCopied (point : Bool) (s t : Cpu) : Prop where
  pc : t.rip = s.rip + (if point then 347#64 else 184#64)
  memory : byteView t.mem = BlsFp12Conjugate.copyWords (byteView s.mem) (copyTarget point s) (copySource point s) (words point)
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbx = s.regs.get .rbx
  input : t.regs.get .rbp = s.regs.get .rbp
  table : t.regs.get .r12 = s.regs.get .r12
  live : t.ms = none

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem copy_output (point : Bool) (s : Cpu) (live : s.ms = none)
    (readable : (copyRegion (copySource point s) (words point)).Valid)
    (writable : (copyRegion (copyTarget point s) (words point)).Valid)
    (separate : (copyRegion (copySource point s) (words point)).Disjoint (copyRegion (copyTarget point s) (words point))) :
    OutputCopied point s (execute (copyBlock point) s) := by
  let setup := execute (copySetup point) s
  have args : setup = { s with
      regs := (s.regs.set .rcx (copySource point s)).set .rdx (copyTarget point s),
      rip := s.rip + (if point then 11#64 else 16#64) } := by
    cases point <;> simp only [setup, copySetup, execute, List.foldl_cons, List.foldl_nil, if_true,
      Bool.false_eq_true, if_false] <;>
      rw [lea_word_effect _ _ _ _ _ live, lea_word_effect _ _ _ _ _ (by exact live)] <;>
      simp (config := {decide := true}) [copySource, copyTarget, Regs.get_set_ne, BitVec.add_assoc]
  have facts := copy_sequence (words point) setup (by rw [args]; exact live)
  have src : setup.regs.get .rcx = copySource point s := by rw [args]; simp
  have dst : setup.regs.get .rdx = copyTarget point s := by rw [args]; simp
  rw [copy_shape, execute_append]
  change OutputCopied point s (execute (copySequence (words point)) setup)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, facts.live⟩
  · rw [facts.pc, args, BitVec.add_assoc]
    cases point <;> rfl
  · rw [facts.memory, src, dst, show setup.mem = s.mem by rw [args]]
    exact copied_words_memory (words point) s.mem _ _ readable writable separate
  · rw [facts.kept .rsp (by decide) (by decide) (by decide), args]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · rw [facts.kept .rbx (by decide) (by decide) (by decide), args]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · rw [facts.kept .rbp (by decide) (by decide) (by decide), args]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · rw [facts.kept .r12 (by decide) (by decide) (by decide), args]
    simp (config := {decide := true}) [Regs.get_set_ne]

#print axioms copy_shape
#print axioms copy_output

end Crypto.BlsSimpleSwu.X86_64
