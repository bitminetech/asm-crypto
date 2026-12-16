import Proofs.KzgFft.X86Args

namespace Crypto.Kzg.Fft.X86_64

open Crypto.Kzg.BatchInverse (Stored residue stored_transfer)
open Crypto.BlsG1Neg (copiedMemory)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 21000
set_option maxHeartbeats 5000000


open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append loadWord saveWord load_word_effect save_word_effect)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)


def pair (bias off : Val) (len : Nat) := [loadWord .rax .rsp (bias+off)
  (if bias+off = 0 then 4 else 5),saveWord .rdi off .rax len]

def moved (s : Cpu) (bias off : Val) (len : Nat) : Cpu :=
  let x := s.mem.readSize .q (s.regs.get .rsp + (bias+off))
  {s with regs := s.regs.set .rax x, rip := s.rip + (if bias+off = 0 then 4#64 else 5#64) + BitVec.ofNat 64 len,
          mem := s.mem.writeSize .q (s.regs.get .rdi + off) x}


theorem pair_effect (s : Cpu) (bias off : Val) (len : Nat) (live : s.ms = none) :
    execute (pair bias off len) s = moved s bias off len := by
  simp only [pair,execute,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live,save_word_effect _ _ _ _ _ (by exact live)]
  simp (config := {decide := true}) [moved] <;> split <;> rfl


def transfers (bias : Val) := pair bias 0 3 ++ pair bias 8 4 ++ pair bias 16 4 ++ pair bias 24 4

structure Copied (s t : Cpu) (src dst : Val) (len : Nat) : Prop where
  pc : t.rip = s.rip + BitVec.ofNat 64 len
  live : t.ms = none
  stable : ∀ r : GPR, r ≠ .rax → r ≠ .rdi → t.regs.get r = s.regs.get r
  memory : byteView t.mem = copiedMemory 4 (byteView s.mem) src dst

def copyLocate := [loadWord .rdi .rsp 40 5]
def scaleLocate := scaleArgsOps.take 3
theorem copy_pairs : copy = copyLocate ++ transfers 56 := by decide +kernel
theorem scale_pairs : scaleCopy = scaleLocate ++ transfers 0 := by decide +kernel

theorem copy_effect (s : Cpu) (live : s.ms = none) :
    Copied s (execute copy s) (s.regs.get .rsp + 56#64) (s.mem.readSize .q (s.regs.get .rsp + 40#64)) 40 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  rw [copy_pairs,execute_append,transfers,execute_append,execute_append,execute_append]
  have start : execute copyLocate s =
      {s with regs := s.regs.set .rdi (s.mem.readSize .q (s.regs.get .rsp + 40#64)),rip := s.rip + 5#64} := by
    simp only [copyLocate,execute,List.foldl_cons,List.foldl_nil]
    rw [load_word_effect _ _ _ _ _ live]
    rfl
  rw [start]
  rw [pair_effect _ 56 0 _ (by exact live),
    pair_effect _ 56 8 _ (by exact live),
    pair_effect _ 56 16 _ (by exact live),
    pair_effect _ 56 24 _ (by exact live)]
  refine ⟨?_,by exact live,?_,?_⟩
  · simp (config := {decide := true}) [moved,BitVec.add_assoc]
  · intro r h i
    simp only [moved,Regs.get_set_ne _ _ _ _ (Ne.symm h),Regs.get_set_ne _ _ _ _ (Ne.symm i)]
  · simp (config := {decide := true}) [moved,copiedMemory,byteView_read64,byteView_write64,
      BitVec.add_assoc,Cpu.getReg,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      full,live,Regs.get_set_same,Regs.get_set_ne]

theorem scale_effect (s : Cpu) (live : s.ms = none) :
    Copied s (execute scaleCopy s) (s.regs.get .rsp) ((s.regs.get .r14 <<< 5) + s.regs.get .rbx) 44 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  rw [scale_pairs,execute_append,transfers,execute_append,execute_append,execute_append]
  conv =>
    enter [2,2,2,2,2]
    simp only [scaleLocate,scaleArgsOps,List.take_succ_cons,List.take_zero,execute,List.foldl_nil,List.foldl_cons]
    rw [step_mov_reg_reg _ _ _ live,step_shift_reg_nonzero .shl .q _ _ (by exact live) (by decide),
      step_add_reg_reg .q _ _ (by exact live)]
  rw [pair_effect _ 0 0 _ (by exact live),
    pair_effect _ 0 8 _ (by exact live),
    pair_effect _ 0 16 _ (by exact live),
    pair_effect _ 0 24 _ (by exact live)]
  refine ⟨?_,by exact live,?_,?_⟩
  · simp (config := {decide := true}) [moved,BitVec.add_assoc]
  · intro r h i
    simp only [moved,Regs.get_set_ne _ _ _ _ (Ne.symm h),Regs.get_set_ne _ _ _ _ (Ne.symm i)]
  · simp (config := {decide := true}) [moved,copiedMemory,byteView_read64,byteView_write64,
      BitVec.add_assoc,Cpu.getReg,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      full,live,Regs.get_set_same,Regs.get_set_ne]

end Crypto.Kzg.Fft.X86_64
