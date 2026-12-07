import Proofs.Ed25519PublicKey.ARM64RootABI
import Proofs.Ed25519PublicKey.ARM64ReboundRootOpen
import Proofs.ARM64.ImportedMemoryLocality

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.HMACSHA256.ARM64 (enteredState frameMem read64_eq_of_cells savedRegister
  writeWords_canRead writeWords_word)
open Crypto.Poly1305.ARM64 (enter_caller reserveLocals)
open Crypto.ARM64.Imported (canRead_cells_eq)

theorem reboundRootSaved_effect (s : Arm64.State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (Rebound.rootSaved s).sp = s.sp - 288#64 ∧
    (Rebound.rootSaved s).mem = frameMem s 96#64 ∧
    (Rebound.rootSaved s).pc = s.pc + 32#64 ∧ (Rebound.rootSaved s).status = s.status := by
  unfold Rebound.rootSaved publicKeySave
  rw [enter_caller s 192#12 aligned frameAligned writable]
  refine ⟨?_, rfl, ?_, rfl⟩
  · change s.sp - 96#64 - 192#64 = s.sp - 288#64
    rw [BitVec.sub_sub]
    rfl
  · change s.pc + 28#64 + 4#64 = s.pc + 32#64
    rw [BitVec.add_assoc]
    rfl

theorem reboundRootSavedFrame (s ready : Arm64.State)
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (readable : ∀ i : Fin 12, s.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (sp : ready.sp = (Rebound.rootSaved s).sp)
    (preserved : ∀ (i : Fin 12) (j : Fin 8),
      let addr := s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
      ready.mem.cells addr = (Rebound.rootSaved s).mem.cells addr) :
    PublicKeySavedFrame s ready := by
  obtain ⟨savedSP, savedMem, _, _⟩ := reboundRootSaved_effect s aligned frameAligned writable
  have stack := sp.trans savedSP
  have top : ready.sp + 192#64 = s.sp - 96#64 := by
    rw [stack, show 288#64 = 96#64 + 192#64 by decide, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  refine ⟨stack, ?_, ?_, ?_⟩
  · rw [top, frameAligned]
    rfl
  · intro i
    rw [top, canRead_cells_eq ready.mem (frameMem s 96#64) _ _ (fun j hj => by
      simpa only [savedMem] using preserved i ⟨j, hj⟩)]
    exact writeWords_canRead _ _ _ _ _ _ (readable i)
  · intro i
    rw [top, read64_eq_of_cells _ (fun j => by simpa only [savedMem] using preserved i j)]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)

end Crypto.Ed25519.PublicKey.ARM64
