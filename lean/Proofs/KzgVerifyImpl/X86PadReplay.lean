import Proofs.KzgVerifyImpl.X86Pad

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (saveWord execute_append)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants wrapper_observations_length)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes observations_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsFp12CyclotomicPow.X86_64 (zeroWord zero_word)

private theorem grants_append (a : Authority) (front back : List Instr) (s : Cpu) :
    DataGrants a (front ++ back) s ↔ DataGrants a front s ∧ DataGrants a back (execute front s) := by
  induction front generalizing s with
  | nil => simp [DataGrants,execute]
  | cons i tail ih =>
    simp only [List.cons_append,DataGrants,ih,execute,List.foldl_cons,and_assoc]

private theorem word_next (p : Val) (i j : Nat) :
    p + 8#64 + BitVec.ofNat 64 (8 * i + j) = p + BitVec.ofNat 64 (8 * (i + 1) + j) := by
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
  congr 2
  omega

private theorem zeros_grants (a : Authority) (s : Cpu) (live : s.ms = none)
    (zero : s.regs.get .rax = 0#64) (n : Nat)
    (write : ∀ i < n, ∀ j < 8, canonical (s.regs.get .rcx + BitVec.ofNat 64 (8 * i + j)) = true ∧
      a.writable (s.regs.get .rcx + BitVec.ofNat 64 (8 * i + j))) :
    DataGrants a (List.replicate n zeroWord).flatten s := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, grants_append]
    refine ⟨⟨⟨[⟨true, s.regs.get .rcx, 8⟩], ?_, ?_⟩, ⟨[], rfl, by simp⟩, trivial⟩, ?_⟩
    · simp [Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, saveWord,
        Crypto.ChaCha20.X86_64.fromReg, Ea.addr, Ea.offset]
    · intro access member p hit
      obtain rfl := List.mem_singleton.mp member
      obtain ⟨j, fits, rfl⟩ := hit
      simpa using write 0 (by omega) j fits
    · rw [zero_word s live zero]
      apply ih _ (by exact live) (by simpa (config := {decide := true}) [Regs.get_set_ne] using zero)
      intro i hi j hj
      simp only [Regs.get_set_same]
      rw [word_next]
      exact write (i + 1) (by omega) j hj

private theorem zeros_public (n : Nat) {s t : Cpu}
    (pc : s.rip = t.rip) (dst : s.regs.get .rcx = t.regs.get .rcx)
    (left : s.ms = none) (right : t.ms = none) (za : s.regs.get .rax = 0#64) (zb : t.regs.get .rax = 0#64) :
    observations (List.replicate n zeroWord).flatten s =
      observations (List.replicate n zeroWord).flatten t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    have head : observations zeroWord s = observations zeroWord t := by
      simp only [zeroWord, saveWord, observations]
      rw [step_mov_mem_reg .q _ .rax left rfl, step_mov_mem_reg .q _ .rax right rfl]
      simp [Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, pc, dst]
    have a := zero_word s left za
    have b := zero_word t right zb
    have body := ih (s := execute zeroWord s) (t := execute zeroWord t)
      (by rw [a, b, pc]) (by rw [a, b]; simpa using congrArg (· + 8#64) dst)
      (by rw [a]; exact left) (by rw [b]; exact right)
      (by rw [a]; simpa (config := {decide := true}) [Regs.get_set_ne] using za)
      (by rw [b]; simpa (config := {decide := true}) [Regs.get_set_ne] using zb)
    simpa only [List.replicate_succ, List.flatten_cons, observations_append] using congrArg₂ List.append head body


theorem pad_same (second : Bool) (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (dst : s.regs.get .r13 = t.regs.get .r13) :
    observations (padCode second) s = observations (padCode second) t := by
  obtain ⟨a,z,_,l,u⟩ := zero_start second s ls
  obtain ⟨b,w,_,r,v⟩ := zero_start second t lt
  rw [padCode,observations_append,observations_append]
  refine congrArg₂ List.append ?_ (zeros_public 6 (by rw [u,v,pc]) (by rw [a,b,dst]) l r z w)
  simp (config := {decide := true}) [zeroStart,observations, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, ls, lt, Cpu.setReg, Cpu.setRip, pc]

theorem pad_linked {fast : Bool} {base : Val} {a : Authority} (second : Bool) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (padPC second)) (live : s.ms = none)
    (image : loaded (bytes fast) base s) (code : CodeAuthority (bytes fast) base a)
    (write : ∀ i < 6, ∀ j < 8,
      canonical (s.regs.get .r13 + padOffset second + BitVec.ofNat 64 (8 * i + j)) = true ∧
      a.writable (s.regs.get .r13 + padOffset second + BitVec.ofNat 64 (8 * i + j))) :
    LinkedReplay (profileWrapperFamily fast base) a s (observations (padCode second) s) (execute (padCode second) s) := by
  have grants : DataGrants a (padCode second) s := by
    rw [padCode,grants_append]
    obtain ⟨p,z,_,l,_⟩ := zero_start second s live
    refine ⟨?_,zeros_grants a _ l z 6 (by rw [p];exact write)⟩
    simp (config := {decide := true}) [zeroStart,DataGrants, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  obtain ⟨_,path⟩ := wrapper_replay_image (pad_checked fast second) pc image code grants (pad_effect second s live).2.1
  have linked := profile_wrapper_linked path
  rw [replay_observes path] at linked
  exact linked

#print axioms pad_same
#print axioms pad_linked

end Crypto.Kzg.VerifyImpl.X86_64
