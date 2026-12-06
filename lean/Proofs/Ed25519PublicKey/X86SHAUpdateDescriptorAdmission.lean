import Proofs.Ed25519PublicKey.X86SHAUpdateFootprint

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Poly1305.X86_64 (CodeAuthority caller_enter_execution entered_caller_state)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsFpNeg.X86_64 (localAccesses)

structure SHAUpdateDescriptorMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  live : s.ms = none
  pc : s.rip = base + 14#64
  text : loaded updateImage base s
  code : CodeAuthority updateImage base auth
  descriptor : ∀ j < 16, canonical (s.regs.get .rsi + 8#64 + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rsi + 8#64 + BitVec.ofNat 64 j)
  count : ∀ j < 8, canonical (s.regs.get .rdi + 64#64 + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rdi + 64#64 + BitVec.ofNat 64 j) ∧
    auth.writable (s.regs.get .rdi + 64#64 + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
theorem seedUpdate_descriptorFromMemory {base auth s} (entry : SHAUpdateDescriptorMemory base auth s) :
    UpdateAccess base auth s updateDescriptorCode := by
  have data : observedDataGrants auth updateDescriptorCode s := by
    apply fragmentDataGrants_fromObservations
    · intro i member u
      simp only [updateDescriptorCode_eq, List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro e present a access p byte
      have listed : a ∈ (blockObservation updateDescriptorCode s).flatMap (fun e => e.2.2) :=
        List.mem_flatMap.mpr ⟨e, present, access⟩
      rw [seedUpdateDescriptor_dataEvents s entry.live] at listed
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at listed
      rcases byte with ⟨j, hj, addr⟩
      change j < a.bytes at hj
      subst p
      rcases listed with rfl | rfl | rfl | rfl
      · exact entry.descriptor j (by change j < 8 at hj; omega)
      · have pos : s.regs.get .rsi + 16#64 + BitVec.ofNat 64 j =
            s.regs.get .rsi + 8#64 + BitVec.ofNat 64 (8 + j) := by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc (s.regs.get .rsi) 8#64 8#64]
          rfl
        change canonical (s.regs.get .rsi + 16#64 + BitVec.ofNat 64 j) = true ∧ auth.readable _
        rw [pos]
        exact entry.descriptor (8 + j) (by change j < 8 at hj; omega)
      · exact ⟨(entry.count j hj).1, (entry.count j hj).2.1⟩
      · exact ⟨(entry.count j hj).1, (entry.count j hj).2.2⟩
  exact fragmentPlacement_fromText (off := 14) (by decide +kernel) entry.pc entry.text entry.code data
    (updateDescriptor_effect s entry.live).live

end Crypto.Ed25519.PublicKey.X86_64
