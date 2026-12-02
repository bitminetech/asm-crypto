import Proofs.AES128CTR.ARM64CTRBatch

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

structure OutsideCtrBatch (s : Arm64.State) (p : BitVec 64) : Prop where
  batch : 64 ≤ (p - s.sp).toNat
  saved : 96 ≤ (p - (s.sp - 96#64)).toNat
  substitution : outsideSboxScratch (s.sp - 96#64 - 288#64) p
  substitutionSaved : 32 ≤ (p - sboxSavedBase (s.sp - 96#64 - 288#64)).toNat
  columns : 64 ≤ (p - (s.sp - 96#64 - 64#64)).toNat

private theorem encryption_preserves_cell (s entry : Arm64.State) (p : BitVec 64) (outside : OutsideCtrBatch s p)
    (stack : entry.sp = s.sp) (input : encrypt4Input entry = s.sp)
    (frame : EncryptFrameAccess entry) (calls : EncryptBodyAccess (encrypt4BodyEntry entry)) :
    (executeEncrypt4 entry).mem.cells p = entry.mem.cells p := by
  obtain ⟨_, bodySP, _, _, blocks, _⟩ := encrypt4_entry_effect entry frame
  have atFrame : encrypt4Frame entry = s.sp - 96#64 := by rw [encrypt4Frame, stack]
  have bodyStack := bodySP.trans atFrame
  have footprint : OutsideRoundFootprint (encrypt4BodyEntry entry) p :=
    ⟨by rw [blocks, input]; exact outside.batch,
      by rw [sboxStack, bodyStack]; exact outside.substitution,
      by rw [sboxStack, bodyStack]; exact outside.substitutionSaved,
      by rw [mixStack, bodyStack]; exact outside.columns⟩
  exact encrypt4_cells entry frame calls footprint (by rw [atFrame]; exact outside.saved)

attribute [local irreducible] runBatch executeEncrypt4

theorem batch_call_preserves_cell (s : Arm64.State) (zero : batchIndex s = 0#64)
    (writes : ∀ i : Fin 8, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (p : BitVec 64) (outside : 64 ≤ (p - s.sp).toNat) :
    (batchEncryptEntry s).mem.cells p = s.mem.cells p := by
  obtain ⟨afterCall, _, _⟩ := (batch_encrypt_call_effect (runBatch s 4)).2.2.2.2
  obtain ⟨afterBatch, _, _, _, _, _, _⟩ := run_batch_effect s 4 (by decide) zero writes
  change (runDecoded batchEncryptCall (runBatch s 4)).mem.cells p = _
  rw [afterCall, afterBatch]
  exact writeWords_outside _ _ _ _ _ outside

attribute [local irreducible] batchEncryptEntry

theorem ctr_batch_cells (s : Arm64.State) (zero : batchIndex s = 0#64)
    (writes : ∀ i : Fin 8, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (frame : EncryptFrameAccess (batchEncryptEntry s))
    (calls : EncryptBodyAccess (encrypt4BodyEntry (batchEncryptEntry s)))
    (p : BitVec 64) (outside : OutsideCtrBatch s p) :
    (executeEncrypt4 (batchEncryptEntry s)).mem.cells p = s.mem.cells p := by
  obtain ⟨input, _, _, _, _, stack, _⟩ := batch_encrypt_entry_effect s zero writes
  have preserve := encryption_preserves_cell s (batchEncryptEntry s) p outside stack input frame calls
  have prepared := batch_call_preserves_cell s zero writes p outside.batch
  exact preserve.trans prepared

end Crypto.AES128CTR.ARM64
