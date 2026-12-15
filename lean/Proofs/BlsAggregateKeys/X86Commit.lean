import Proofs.BlsAggregateKeys.X86Empty
import Proofs.BlsAggregateKeys.X86Start
import Proofs.BlsG1Neg.X86CopyMemory
import Proofs.BlsFp12Conjugate.CopyMemory

namespace Crypto.BlsAggregateKeys.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.BlsG1Neg.X86_64 (copySequence copy_sequence copied_words_memory)
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Add.Standard.X86_64 (clearEax clear_register)
open Crypto.X86_64 (byteView)
open Crypto.BlsFp12Conjugate (copyWords)

set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

def commitArgs := [move .rcx .rsp, move .rdx .rbp]
theorem commit_bytes : commit = commitArgs ++ copySequence 18 ++ [clearEax] := by decide +kernel

theorem output_args (s : Cpu) (live : s.ms = none) :
    let t := execute commitArgs s
    t.regs.get .rcx = s.regs.get .rsp ∧ t.regs.get .rdx = s.regs.get .rbp ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none ∧ t.mem = s.mem ∧ t.rip = s.rip + 6#64 := by
  simp (config := {decide := true}) [commitArgs,execute,move_effect,Regs.get_set_ne,Regs.get_set_same,
    live,BitVec.add_assoc]

theorem success_effect (s : Cpu) (live : s.ms = none) :
    let t := execute [clearEax] s
    t.regs.get .rax = 0#64 ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none ∧
    t.mem = s.mem ∧ t.rip = s.rip + 2#64 := by
  simp (config := {decide := true}) [execute,clearEax,clear_register,Regs.get_set_ne,Regs.get_set_same,live]

theorem commit_effect (s : Cpu) (live : s.ms = none)
    (sv : (copyRegion (s.regs.get .rsp) 18).Valid)
    (dv : (copyRegion (s.regs.get .rbp) 18).Valid)
    (sep : (copyRegion (s.regs.get .rsp) 18).Disjoint (copyRegion (s.regs.get .rbp) 18)) :
    let t := execute commit s
    t.regs.get .rax = 0#64 ∧ byteView t.mem = copyWords (byteView s.mem)
      (s.regs.get .rbp) (s.regs.get .rsp) 18 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none ∧ t.rip = s.rip + 260#64 := by
  rw [commit_bytes,execute_append,execute_append]
  let u := execute commitArgs s
  obtain ⟨src,dst,sp,alive,m,pc⟩ := output_args s live
  have g := copy_sequence 18 u alive
  obtain ⟨ret,stack,ok,mem,next⟩ := success_effect (execute (copySequence 18) u) g.live
  refine ⟨ret,?_,stack.trans ((g.kept _ (by decide) (by decide) (by decide)).trans sp),ok,?_⟩
  · rw [mem,g.memory]
    simp only [u,src,dst,m]
    exact copied_words_memory _ _ _ _ sv dv sep
  · rw [next,g.pc]
    simp only [u,pc,BitVec.add_assoc]
    rfl

end Crypto.BlsAggregateKeys.X86_64
