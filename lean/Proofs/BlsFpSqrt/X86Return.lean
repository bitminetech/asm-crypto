import Proofs.BlsFpSqrt.X86Code
import Proofs.BlsG1Neg.X86CopyMemory
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.BlsFpSqrt.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append leaWord lea_word_effect caller_leave_execution)
open Crypto.BlsG1Neg.X86_64 (copySequence copy_sequence copiedMemory)
open Crypto.HMACSHA256.X86_64 (returnCode restoredState restored_stack_and_link)

def copySetup : List Instr := [leaWord .rcx .rsp 0 4, leaWord .rdx .rbx 0 3]
def copied (s : Cpu) : Cpu := execute (copySetup ++ copySequence 6) s

def setStatus (n : Val) : Instr := ⟨.mov .d (.reg .rax) (.imm n), 5⟩
def finish (n : Val) : List Instr := setStatus n :: returnCode 104#64 4

theorem tail_checked : success.mapM decodeChunk = some ((copySetup ++ copySequence 6) ++ finish 0) ∧
    failure.mapM decodeChunk = some (finish 10) := by decide +kernel

structure Copied (s out : Cpu) : Prop where
  pc : out.rip = s.rip + 91#64
  mem : out.mem = copiedMemory 6 s.mem (s.regs.get .rsp) (s.regs.get .rbx)
  live : out.ms = none
  saved : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → out.regs.get r = s.regs.get r

theorem copy_result (s : Cpu) (live : s.ms = none) : Copied s (copied s) := by
  have ready (x : Cpu) (running : x.ms = none) :
      execute copySetup x =
        { x with
          regs := (x.regs.set .rcx (x.regs.get .rsp)).set .rdx (x.regs.get .rbx)
          rip := x.rip + 7#64 } := by
    simp only [copySetup, execute, List.foldl_cons, List.foldl_nil]
    rw [lea_word_effect _ _ _ _ _ running, lea_word_effect _ _ _ _ _ (by exact running)]
    simp (config := {decide := true}) [Regs.get_set_ne, BitVec.add_assoc]
  unfold copied
  rw [execute_append, ready _ live]
  let start := { s with
    regs := (s.regs.set .rcx (s.regs.get .rsp)).set .rdx (s.regs.get .rbx)
    rip := s.rip + 7#64 }
  change Copied s (execute (copySequence 6) start)
  have h := copy_sequence 6 start live
  refine ⟨?_, ?_, h.live, ?_⟩
  · rw [h.pc]
    change s.rip + 7#64 + 84#64 = _
    rw [BitVec.add_assoc]
    rfl
  · rw [h.memory]
    simp (config := {decide := true}) [start, Regs.get_set_ne]
  · intro r a b d
    rw [h.kept r a b d]
    simp [start, Regs.get_set_ne _ _ _ _ b.symm, Regs.get_set_ne _ _ _ _ d.symm]

def reported (s : Cpu) (n : Val) : Cpu :=
  { s with
    regs := s.regs.set .rax (Value.writeView .d (s.regs.get .rax) (Value.trunc .d n))
    rip := s.rip + 5#64 }

theorem report (s : Cpu) (n : Val) (live : s.ms = none) :
    step (setStatus n) s = reported s n := by
  rw [setStatus, step_mov_reg_imm .d .rax n live]
  rfl

theorem run_finish (s : Cpu) (n : Val) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 152#64)) = true) :
    execute (finish n) s = restoredState (reported s n) 104#64 4 := by
  have address : (reported s n).regs.get .rsp + 104#64 + 48#64 =
      s.regs.get .rsp + 152#64 := by
    simp (config := {decide := true}) [reported, Regs.get_set_ne, BitVec.add_assoc]
  have target' : canonical ((reported s n).mem.readSize .q ((reported s n).regs.get .rsp + 104#64 + 48#64)) = true := by
    rw [address]
    exact target
  change execute (returnCode 104#64 4) (step (setStatus n) s) = _
  rw [report _ _ live]
  exact caller_leave_execution _ _ _ live target'

theorem failure_no_memory_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 152#64)) = true) :
    (execute (finish 10) s).mem = s.mem := by
  rw [run_finish _ _ live target]
  exact (restored_stack_and_link _ _ _).2.2

end Crypto.BlsFpSqrt.X86_64
