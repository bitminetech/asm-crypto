import Proofs.KzgFrInverse.ARMPowerInputs

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.Kzg.FrPow (ExponentWords)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64
  (frameMem savedRegister writeWords_canRead writeWords_canWrite)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)

theorem words_readable (m : Arm64.Memory) (dst src : Word) (n : Nat) (words : Nat → Word)
    (read : ReadBlock m src) : ReadBlock (Crypto.HMACSHA256.ARM64.writeWords m dst words n) src :=
  ⟨writeWords_canRead _ _ _ _ _ _ read.first, writeWords_canRead _ _ _ _ _ _ read.second,
    writeWords_canRead _ _ _ _ _ _ read.third, writeWords_canRead _ _ _ _ _ _ read.fourth⟩

theorem words_writable (m : Arm64.Memory) (dst src : Word) (n : Nat) (words : Nat → Word)
    (write : WriteBlock m src) : WriteBlock (Crypto.HMACSHA256.ARM64.writeWords m dst words n) src := by
  exact ⟨by simpa only [writeWords_canWrite] using write.first,
    by simpa only [writeWords_canWrite] using write.second,
    by simpa only [writeWords_canWrite] using write.third,
    by simpa only [writeWords_canWrite] using write.fourth⟩

theorem PowerInputs.before_copy {base : Word} {s : State} {e : ExponentWords} (a : PowerInputs base s e) : InputGrants s := by
  have source : ReadBlock s.mem (sourceArea s).base :=
    read_block _ _ a.source a.sourceRead (by change 32 ≤ 32; decide)
  have write := a.local_write 32 (by decide)
  refine ⟨a.frame_grants, a.source, ?_, ?_, ?_, ?_⟩
  · exact a.copy_valid
  · exact sibling_disjoint (a.disjoint a.stackSource 32 32 (by decide))
  · exact words_readable _ _ _ _ _ source
  · exact words_writable _ _ _ _ _ write

theorem PowerInputs.preserve_saved_write {base : Word} {s : State} {e : ExponentWords} (a : PowerInputs base s e)
    {src : Region} (valid : src.Valid) (apart : (localArea s).Disjoint src) (fits : 32 ≤ src.bytes) :
    readLimbs (frameMem s 96) src.base = readLimbs s.mem src.base := by
  have matchSaved := write_other_words s.mem (fun i => s.readReg64 (savedRegister i)) 12 (localSave s) src
    rfl a.saved_valid valid (a.disjoint apart 64 96 (by decide)) fits
  rw [local_save_base] at matchSaved
  exact matchSaved

theorem PowerInputs.initialization {base : Word} {s : State} {e : ExponentWords} (a : PowerInputs base s e) : InitialGrants s := by
  let input := a.before_copy
  have after := after_input s input
  have one : ReadBlock s.mem (literalOne s).base := read_block _ _ a.one a.oneRead (by change 32 ≤ 32; decide)
  have old : WriteBlock s.mem (localAcc s).base := a.local_write 0 (by decide)
  rw [local_acc_base] at old
  refine ⟨input, a.one, ?_, ?_, ?_, ?_, ?_⟩
  · have valid : Region.Valid ⟨(localAcc s).base, 32⟩ := a.acc_valid
    rwa [local_acc_base] at valid
  · have aside := sibling_disjoint (a.disjoint a.stackOne 0 32 (by decide))
    change (literalOne s).Disjoint ⟨(localAcc s).base, 32⟩ at aside
    rw [local_acc_base] at aside
    exact aside
  · rw [after.mem]
    exact words_readable _ _ _ _ _ (words_readable _ _ _ _ _ one)
  · rw [after.mem]
    exact words_writable _ _ _ _ _ (words_writable _ _ _ _ _ old)
  · rw [after.mem]
    have external := write_limbs_other (frameMem s 96) (readLimbs (frameMem s 96) (s.readReg64 .x1))
      (localCopy s) (literalOne s) rfl a.copy_valid a.one (a.disjoint a.stackOne 32 32 (by decide)) (by change 32 ≤ 32; decide)
    exact external.trans ((a.preserve_saved_write a.one a.stackOne (by change 32 ≤ 32; decide)).trans a.oneMatch)

end Crypto.Kzg.FrInverse.ARM64
