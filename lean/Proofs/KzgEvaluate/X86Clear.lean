import Proofs.KzgEvaluate.X86Latch

namespace Crypto.Kzg.Evaluate.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (saveWord save_word_effect)
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Kzg.BatchInverse.X86_64 (zeroStatus zero_status_step)

theorem rewind_effect (s : Cpu) (live : s.ms = none) :
    execute rewind s = {s with rip := s.rip + 9#64, mem := s.mem.writeSize .q (counter s) 0} := by
  rw [rewind_bytes]
  exact Crypto.Poly1305.X86_64.store_immediate_effect s .rsp 32#64 0#64 9 live

open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)

theorem start_effect (s : Cpu) (live : s.ms = none) :
    let t := execute start s
    t.regs = s.regs.set .rax 0 ∧ t.rip = s.rip + 7#64 ∧
    t.mem = s.mem.writeSize .q (counter s) 0 ∧ t.ms = none := by
  have code : start = [zeroStatus,saveWord .rsp 32 .rax 5] := by decide +kernel
  simp only [code,execute,List.foldl_cons,List.foldl_nil]
  rw [zero_status_step _ live, save_word_effect _ _ _ _ _ (by exact live)]
  simp (config := {decide := true}) [live,counter,BitVec.add_assoc]

theorem clear_effect (s : Cpu) (live : s.ms = none) :
    let t := execute clear s
    t.regs = ((s.regs.set .rcx (s.regs.get .rbx)).set .rax 0).set .rcx (s.regs.get .rbx + 32#64) ∧
    t.rip = s.rip + 42#64 ∧
    byteView t.mem = (writeWords (byteView s.mem) (s.regs.get .rbx) (fun _ => 0) 4).write64
      (counter s) 0 ∧ t.ms = none := by
  have code : clear = [leaWord .rcx .rbx 0 3,zeroStatus,
    saveWord .rcx 0 .rax 3,leaWord .rcx .rcx 8 4,
    saveWord .rcx 0 .rax 3,leaWord .rcx .rcx 8 4,
    saveWord .rcx 0 .rax 3,leaWord .rcx .rcx 8 4,
    saveWord .rcx 0 .rax 3,leaWord .rcx .rcx 8 4] ++ rewind := by decide +kernel
  rw [code,Crypto.Poly1305.X86_64.execute_append]
  simp only [show ∀ t, execute [leaWord .rcx .rbx 0 3,zeroStatus,
    saveWord .rcx 0 .rax 3,leaWord .rcx .rcx 8 4,
    saveWord .rcx 0 .rax 3,leaWord .rcx .rcx 8 4,
    saveWord .rcx 0 .rax 3,leaWord .rcx .rcx 8 4,
    saveWord .rcx 0 .rax 3,leaWord .rcx .rcx 8 4] t =
      step (leaWord .rcx .rcx 8 4) (step (saveWord .rcx 0 .rax 3)
      (step (leaWord .rcx .rcx 8 4) (step (saveWord .rcx 0 .rax 3)
      (step (leaWord .rcx .rcx 8 4) (step (saveWord .rcx 0 .rax 3)
      (step (leaWord .rcx .rcx 8 4) (step (saveWord .rcx 0 .rax 3)
      (step zeroStatus (step (leaWord .rcx .rbx 0 3) t))))))))) from fun _ => rfl]
  rw [lea_word_effect _ _ _ _ _ live,zero_status_step _ (by exact live)]
  simp (disch := exact live) only [save_word_effect,lea_word_effect]
  rw [rewind_effect _ (by exact live)]
  simp (config := {decide := true}) [writeWords,byteView_write64,live,BitVec.add_assoc,counter,
    Regs.get_set_same,Regs.get_set_ne,Regs.set_set_same]

end Crypto.Kzg.Evaluate.X86_64
