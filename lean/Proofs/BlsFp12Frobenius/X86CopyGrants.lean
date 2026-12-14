import Proofs.BlsFp12Frobenius.X86DataGrants
import Proofs.BlsFp12Frobenius.X86Copy

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFp12Conjugate.X86_64 (copyWord)

private theorem word_grants (a : Authority) (s : Cpu) (live : s.ms = none)
    (read : ∀ p, DataByte ⟨false, src s, 8⟩ p → canonical p = true ∧ a.readable p)
    (write : ∀ p, DataByte ⟨true, dst s, 8⟩ p → canonical p = true ∧ a.writable p) :
    DataGrants a copyWord s := by
  unfold copyWord
  refine ⟨⟨[⟨false, src s, 8⟩], ?_, ?_⟩, ?_⟩
  · simp [wrapperAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg, src, positionLoad, degreeLoad]
  · intro access hit p held
    obtain rfl := List.mem_singleton.mp hit
    exact read p held
  refine ⟨⟨[⟨true, dst s, 8⟩], ?_, ?_⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩
  · rw [step_mov_reg_mem .q .rax _ live rfl]
    simp [wrapperAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg, dst, positionLoad, degreeLoad,
      Regs.get_set_ne]
  · intro access hit p held
    obtain rfl := List.mem_singleton.mp hit
    exact write p held

set_option maxRecDepth 14000 in
theorem copy_grants (a : Authority) (s : Cpu) (live : s.ms = none)
    (outFit : (copiedRegion (dst s) 6).Valid) (inFit : (copiedRegion (src s) 6).Valid)
    (separate : (copiedRegion (dst s) 6).Disjoint (copiedRegion (src s) 6))
    (read : Read (copiedRegion (src s) 6) a) (write : Write (copiedRegion (dst s) 6) a)
    (n : Nat) (fits : n ≤ 6) : DataGrants a (List.replicate n copyWord).flatten s := by
  induction n with
  | zero => trivial
  | succ n ih =>
    simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, data_grants_append]
    refine ⟨ih (by omega), ?_⟩
    let after := execute (List.replicate n copyWord).flatten s
    have result := copy_prefix s live outFit inFit (.inr separate) n (by omega)
    apply word_grants _ after result.live
    · rintro p ⟨j, fit, rfl⟩
      rw [result.source, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply read
      exact caller_region_contains_offset _ inFit _ (by change 8*n+j < 48; change j < 8 at fit; omega)
    · rintro p ⟨j, fit, rfl⟩
      rw [result.target, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply write
      exact caller_region_contains_offset _ outFit _ (by change 8*n+j < 48; change j < 8 at fit; omega)

end Crypto.BlsFp12Frobenius.X86_64
