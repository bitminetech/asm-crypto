import Proofs.KzgFrMul.X86Access
import Proofs.X25519Mul.X86Public
import Proofs.BlsG1Neg.X86CopyTrace

namespace Crypto.Kzg.FrInverse.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (DataGrants localAccesses data_grants_append execute_append)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)
open Crypto.BlsG1Neg.X86_64 (copyWord copyWordState copy_word_effect copy_word_public copySequence)
open Crypto.X86_64 (Event)

theorem data_pair_grants {a : Authority} {s : Cpu} {op : Instr} {event : Crypto.ARM64.Imported.DataAccess}
    (observed : localAccesses s op = some [event]) (granted : DataPermitted a event) :
    ∃ events, localAccesses s op = some events ∧ ∀ d ∈ events, DataPermitted a d :=
  ⟨[event], observed, fun d hit => List.mem_singleton.mp hit ▸ granted⟩

theorem copy_grants {a : Authority} (count : Nat) (s : Cpu) (live : s.ms = none)
    (read : ∀ i < count, DataPermitted a ⟨false, s.regs.get .rcx + BitVec.ofNat 64 (8 * i), 8⟩)
    (write : ∀ i < count, DataPermitted a ⟨true, s.regs.get .rdx + BitVec.ofNat 64 (8 * i), 8⟩) :
    DataGrants a (copySequence count) s := by
  induction count generalizing s with
  | zero => trivial
  | succ k ih =>
    rw [show copySequence (k + 1) = copyWord ++ copySequence k by simp [copySequence, List.replicate_succ],
      data_grants_append]
    have canRead := read 0 (by omega)
    have canWrite := write 0 (by omega)
    have h0 : BitVec.ofNat 64 (8 * 0) = 0#64 := rfl
    rw [h0, BitVec.add_zero] at canRead canWrite
    have stored : (step (Crypto.Poly1305.X86_64.loadWord .rax .rcx 0 3) s).regs.get .rdx = s.regs.get .rdx := by
      rw [Crypto.BlsG1Neg.X86_64.read_word _ live, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rdx)]
    have hRead :
        localAccesses s (Crypto.Poly1305.X86_64.loadWord .rax .rcx 0 3) =
          some [⟨false, s.regs.get .rcx, 8⟩] := by
      simp [Crypto.Poly1305.X86_64.loadWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
        Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Crypto.ChaCha20.X86_64.fromReg]
    have hWrite :
        localAccesses (step (Crypto.Poly1305.X86_64.loadWord .rax .rcx 0 3) s)
          (Crypto.Poly1305.X86_64.saveWord .rdx 0 .rax 3) = some [⟨true, s.regs.get .rdx, 8⟩] := by
      simp [Crypto.Poly1305.X86_64.saveWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
        Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset,
        Crypto.ChaCha20.X86_64.fromReg]
      exact stored
    refine ⟨⟨data_pair_grants hRead canRead, data_pair_grants hWrite canWrite,
      ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩, ?_⟩
    rw [copy_word_effect _ live]
    obtain ⟨src, dst, _, active, _⟩ := copy_word_public s
    apply ih _ (active.trans live)
    · intro i hi
      rw [src, BitVec.add_assoc, show 8#64 + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (8 * (i + 1)) by
        rw [Nat.mul_succ, BitVec.ofNat_add, BitVec.add_comm]]
      exact read (i + 1) (by omega)
    · intro i hi
      rw [dst, BitVec.add_assoc, show 8#64 + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (8 * (i + 1)) by
        rw [Nat.mul_succ, BitVec.ofNat_add, BitVec.add_comm]]
      exact write (i + 1) (by omega)

theorem copy_word_trace (s : Cpu) (live : s.ms = none) :
    publicEvents copyWord s = Crypto.BlsG1Neg.X86_64.copyEvents s.rip (s.regs.get .rcx) (s.regs.get .rdx) := by
  change Crypto.BlsG1Neg.X86_64.observations copyWord s = _
  exact Crypto.BlsG1Neg.X86_64.copy_word_events s live

theorem copy_trace (n : Nat) (s : Cpu) (live : s.ms = none) :
    publicEvents (copySequence n) s =
      Crypto.BlsG1Neg.X86_64.copyEventsSeries s.rip (s.regs.get .rcx) (s.regs.get .rdx) n := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    obtain ⟨src, dst, pc, active, _⟩ := copy_word_public s
    rw [show copySequence (k + 1) = copyWord ++ copySequence k by simp [copySequence, List.replicate_succ],
      publicEvents_append, copy_word_trace s live, copy_word_effect _ live,
      ih _ (active.trans live), src, dst, pc]
    rfl

end Crypto.Kzg.FrInverse.X86_64
