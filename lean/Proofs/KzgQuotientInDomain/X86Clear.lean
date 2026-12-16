import Proofs.KzgQuotientInDomain.X86Latch

namespace Crypto.Kzg.QuotientInDomain.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (saveWord save_word_effect)
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Kzg.BatchInverse.X86_64 (zeroStatus zero_status_step)

theorem start_effect (s : Cpu) (live : s.ms = none) :
    execute start s = {s with rip := s.rip + 9#64, mem := s.mem.writeSize .q (counter s) 0} := by
  rw [start_bytes]
  exact Crypto.Poly1305.X86_64.store_immediate_effect s .rsp 32#64 0#64 9 live

theorem clear_effect (s : Cpu) (live : s.ms = none) :
    let t := execute clear s
    t.regs = s.regs.set .rax 0 ∧ t.rip = s.rip + 26#64 ∧
      byteView t.mem = (writeWords (byteView s.mem) (s.regs.get .rbx) (fun _ => 0) 4).write64
        (counter s) 0 ∧ t.ms = none := by
  have code : clear = [zeroStatus,saveWord .rbx 0 .rax 3,saveWord .rbx 8 .rax 4,
      saveWord .rbx 16 .rax 4, saveWord .rbx 24 .rax 4] ++ start := by decide +kernel
  rw [code,Crypto.Poly1305.X86_64.execute_append]
  simp only [show ∀ t, execute [zeroStatus,saveWord .rbx 0 .rax 3,saveWord .rbx 8 .rax 4,
      saveWord .rbx 16 .rax 4,saveWord .rbx 24 .rax 4] t =
      step (saveWord .rbx 24 .rax 4) (step (saveWord .rbx 16 .rax 4)
        (step (saveWord .rbx 8 .rax 4) (step (saveWord .rbx 0 .rax 3) (step zeroStatus t)))) from fun _ => rfl]
  rw [zero_status_step _ live,save_word_effect _ _ 0 _ _ (by exact live),
    save_word_effect _ _ 8 _ _ (by exact live),save_word_effect _ _ 16 _ _ (by exact live),
    save_word_effect _ _ 24 _ _ (by exact live),start_effect _ (by exact live)]
  simp (config := {decide := true}) [writeWords,byteView_write64,live,BitVec.add_assoc,counter]

end Crypto.Kzg.QuotientInDomain.X86_64
