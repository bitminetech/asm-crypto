import Proofs.KzgVerifyBlobKzgProofBatch.X86PacketPad

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketPad

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (saveWord execute_append)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants wrapper_observations_length)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes observations_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsFp12CyclotomicPow.X86_64 (zeroWord zero_word)

open Crypto.Kzg.CellChallenge.X86_64 (eventsFor observes)
private theorem append (a b : List Instr) (s : Cpu) :
    eventsFor (a ++ b) s = eventsFor a s ++ eventsFor b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append,eventsFor,ih,execute,List.foldl_cons]

private theorem zeros_public (n : Nat) {s t : Cpu}
    (pc : s.rip = t.rip) (dst : s.regs.get .rcx = t.regs.get .rcx)
    (left : s.ms = none) (right : t.ms = none) (za : s.regs.get .rax = 0#64) (zb : t.regs.get .rax = 0#64) :
    eventsFor (List.replicate n zeroWord).flatten s =
      eventsFor (List.replicate n zeroWord).flatten t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    have head : eventsFor zeroWord s = eventsFor zeroWord t := by
      simp only [zeroWord, saveWord, eventsFor]
      rw [step_mov_mem_reg .q _ .rax left rfl, step_mov_mem_reg .q _ .rax right rfl]
      simp [observes,
        Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, pc, dst]
    have a := zero_word s left za
    have b := zero_word t right zb
    have body := ih (s := execute zeroWord s) (t := execute zeroWord t)
      (by rw [a, b, pc]) (by rw [a, b]; simpa using congrArg (· + 8#64) dst)
      (by rw [a]; exact left) (by rw [b]; exact right)
      (by rw [a]; simpa (config := {decide := true}) [Regs.get_set_ne] using za)
      (by rw [b]; simpa (config := {decide := true}) [Regs.get_set_ne] using zb)
    simpa only [List.replicate_succ, List.flatten_cons, append] using congrArg₂ List.append head body


theorem pad_same (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (dst : s.regs.get .r12 = t.regs.get .r12) :
    eventsFor (padCode) s = eventsFor (padCode) t := by
  obtain ⟨a,z,_,l,u⟩ := zero_start s ls
  obtain ⟨b,w,_,r,v⟩ := zero_start t lt
  rw [padCode,append,append]
  refine congrArg₂ List.append ?_ (zeros_public 6 (by rw [u,v,pc]) (by rw [a,b,dst]) l r z w)
  simp (config := {decide := true}) [zeroStart,eventsFor, observes,
        Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, ls, lt, Cpu.setReg, Cpu.setRip, pc]


#print axioms pad_same

end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketPad
