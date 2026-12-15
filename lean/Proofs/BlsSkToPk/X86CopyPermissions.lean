import Proofs.BlsG1Mul.X86InfinityTrace
import Proofs.BlsG1Mul.X86OneCopyGrants
import Proofs.BlsG1Neg.X86CopyTrace

namespace Crypto.BlsSkToPk.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants localAccesses data_grants_append loadWord saveWord)
open Crypto.BlsG1Neg.X86_64 (copyWord copySequence copyWordState copy_word_public copy_word_effect
  read_word store_word address address_effect copyEvents copyEventsSeries)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append one_limb_grants copyOneLimb)
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord WriteWord copyAddress)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def WordGrants (a : Authority) (src dst : Val) (n : Nat) :=
  ∀ i < n, ReadWord a (src + BitVec.ofNat 64 (8 * i)) ∧ WriteWord a (dst + BitVec.ofNat 64 (8 * i))

theorem word_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    (read : ReadWord a (s.regs.get .rcx)) (write : WriteWord a (s.regs.get .rdx)) :
    DataGrants a copyWord s := by
  have shape : copyWord = copyOneLimb 0 ++ [address .rcx .rcx 8 4,address .rdx .rdx 8 4] := by decide +kernel
  rw [shape,data_grants_append]
  exact ⟨one_limb_grants s a 0 live (by simpa [copyAddress] using read) (by simpa using write),
    ⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem word_trace (s : Cpu) (live : s.ms = none) :
    parentTrace copyWord s = copyEvents s.rip (s.regs.get .rcx) (s.regs.get .rdx) := by
  simp only [copyWord,parentTrace,observes_eq]
  rw [read_word _ live,store_word _ (by exact live),address_effect _ .rcx .rcx 8 4 (by exact live)]
  simp (config := {decide := true}) [copyEvents,Regs.get_set_ne,loadWord,saveWord,address,localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    Ea.addr,Ea.offset,fromReg,BitVec.add_assoc]

theorem xy_permissions (n : Nat) (s : Cpu) (a : Authority) (live : s.ms = none)
    (g : WordGrants a (s.regs.get .rcx) (s.regs.get .rdx) n) :
    DataGrants a (copySequence n) s ∧
    parentTrace (copySequence n) s = copyEventsSeries s.rip (s.regs.get .rcx) (s.regs.get .rdx) n := by
  induction n generalizing s with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih =>
    let next := copyWordState s
    obtain ⟨source,target,pc,still,_⟩ := copy_word_public s
    have rest : WordGrants a (next.regs.get .rcx) (next.regs.get .rdx) n := by
      rw [source,target]
      intro i hi
      have h := g (i+1) (by omega)
      simpa only [Nat.mul_add,Nat.mul_one,Nat.add_comm (8 * i),BitVec.ofNat_add,BitVec.add_assoc] using h
    have fst := g 0 (by omega)
    simp only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] at fst
    have sub := ih next (still.trans live) rest
    rw [show copySequence (n + 1) = copyWord ++ copySequence n by simp [copySequence,List.replicate_succ],
      data_grants_append,parent_trace_append,word_trace _ live,copy_word_effect _ live,sub.2,source,target,pc]
    exact ⟨⟨word_grants s a live fst.1 fst.2,sub.1⟩,rfl⟩

end Crypto.BlsSkToPk.X86_64
