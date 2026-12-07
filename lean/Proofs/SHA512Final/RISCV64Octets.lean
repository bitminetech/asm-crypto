import Proofs.SHA512Final.RISCV64Frame
import Proofs.SHA512OneShot.PaddingOctets
import Proofs.SHA512Blocks.RISCV64OrdinaryBlockPadding

namespace Crypto.SHA512Final.RISCV64

set_option backward.isDefEq.respectTransparency true

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Reference.SHA512Final (Input)
open Crypto.Reference.SHA512Digest (firstPadBlock lastPadBlock blockAt)
open Crypto.Reference.SHA512Block (Block)
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512Blocks.RISCV64 (snapshot argumentBlocks addresses)
open Crypto.SHA512Blocks.RISCV64.Caller
open Crypto.SHA512OneShot (blockFromBytes readBlock_fromOctets firstPad_fromOctets lastPad_fromOctets)
open Crypto.SHA512OneShot.RISCV64 (writeEncodedLength writeEncodedLength_result LengthResult clearSecondBlock)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.ChaCha20 (readBytes)

structure Octets (s : CPU) (input : Input) : Prop where
  tail : ∀ j : Fin (input.count.toNat % 128),
    (chosen s input).mem.read8 (buffer s + BitVec.ofNat 64 j.val) = (input.tail.get j).toBitVec
  marker : (chosen s input).mem.read8 (buffer s + BitVec.ofNat 64 (input.count.toNat % 128)) = 128#8
  zeros : ∀ j, input.count.toNat % 128 < j → j < 128 →
    (chosen s input).mem.read8 (buffer s + BitVec.ofNat 64 j) = 0#8

theorem buffer_in_context {base s input} (entry : MarkerEntry base s input) (j : Nat) (fits : j < 128) :
    (context s).Contains (buffer s + BitVec.ofNat 64 j) := by
  unfold buffer
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add]
  exact in_context entry _ (by omega)

set_option maxRecDepth 16384 in
theorem selected_octets {base s input} (entry : PaddingEntry base s input) (tail : TailLoaded s input) :
    Octets s input := by
  let pad := padDone s input
  let saved := seedFinalizeEntered s
  have proof := padded_effect entry
  have ram (j : Nat) :
      (chosen s input).mem.read8 (buffer s + BitVec.ofNat 64 j) =
        pad.mem.read8 (seedBuffer saved + BitVec.ofNat 64 j) :=
    (congrArg (fun m : Arm64.Memory => m.read8 (buffer s + BitVec.ofNat 64 j)) (chosen_memory entry)).trans
      (congrArg (fun q : Addr => pad.mem.read8 (q + BitVec.ofNat 64 j)) (padded_buffer s).symm)
  refine ⟨?_, (ram _).trans proof.marker, fun j a b => (ram j).trans (proof.zeroes j a b)⟩
  intro j
  let p := buffer s + BitVec.ofNat 64 j.val
  have fits := j.isLt.trans (Nat.mod_lt _ (by decide : 0 < 128))
  exact (ram j.val).trans ((proof.message _ j.isLt).trans
    ((congrArg (fun q : Addr => saved.mem.read8 (q + BitVec.ofNat 64 j.val)) (padded_buffer s)).trans
      ((read8_of_cell p (saved_keeps_context entry.toMarkerEntry p (buffer_in_context entry.toMarkerEntry j.val fits))).trans
        (tail j))))

set_option maxRecDepth 16384 in
theorem extra_octets {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) (tail : TailLoaded s input)
    (long : 112 ≤ input.count.toNat % 128) :
    let core := extraEntry (chosen s input)
    blockFromBytes core.mem (core.reg 11#5) = firstPadBlock (paddingWitness input) := by
  let core := extraEntry (chosen s input)
  have gate := extra_dispatch entry.toDispatchEntry scope permissions long
  have octets := selected_octets entry.toPaddingEntry tail
  have preserved (j : Nat) (fit : j < 128) :
      core.mem.read8 (buffer s + BitVec.ofNat 64 j) =
        (chosen s input).mem.read8 (buffer s + BitVec.ofNat 64 j) :=
    read8_of_cell _ (extra_keeps_context entry _ (buffer_in_context entry.toMarkerEntry j fit))
  have address : core.reg 11#5 = buffer s := gate.site.data
  change blockFromBytes core.mem (core.reg 11#5) = _
  refine (congrArg (blockFromBytes core.mem) address).trans ?_
  apply firstPad_fromOctets
  · simpa only [paddingWitness_size] using long
  · intro j fits
    have fit : j < input.count.toNat % 128 := by simpa only [paddingWitness_size] using fits
    have raw := (preserved j (fit.trans (Nat.mod_lt _ (by decide)))).trans (octets.tail ⟨j, fit⟩)
    exact ((congrArg UInt8.ofBitVec raw).trans (UInt8.ofBitVec_toBitVec _)).trans (paddingWitness_tail input j fit).symm
  · rw [paddingWitness_size]
    exact (preserved _ (Nat.mod_lt _ (by decide))).trans octets.marker
  · intro j after fit
    exact (preserved j fit).trans (octets.zeros j (by simpa only [paddingWitness_size] using after) fit)

private theorem seal_cell (s : CPU) (p : Addr)
    (held : (lastEntry s).mem.cells p = (sealedLength s).mem.cells p) :
    (lastEntry s).mem.cells p = (writeEncodedLength s).mem.cells p :=
  held.trans (congrArg (fun u : CPU => u.mem.cells p) (sealedLength_written s))

set_option maxRecDepth 16384 in
theorem last_keeps_sealed {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) (p : Addr)
    (within : (context s).Contains p) :
    (lastEntry (lengthReady s input)).mem.cells p = (writeEncodedLength (lengthReady s input)).mem.cells p :=
  seal_cell (lengthReady s input) p (last_args_keep entry scope permissions p (count_slot_gap entry p within))

set_option maxRecDepth 16384 in
theorem cleared_octet {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) (long : 112 ≤ input.count.toNat % 128)
    (j : Nat) (fit : j < 112) :
    (extraCleared (chosen s input)).mem.read8 (buffer s + BitVec.ofNat 64 j) = 0#8 := by
  let back := extraReturned (chosen s input)
  let write := fun (q : Addr) => Crypto.HMACSHA256.ARM64.writeWords back.mem q (fun _ => (0#64 : Addr)) 14
  let k : Fin 8 := ⟨j % 8, Nat.mod_lt _ (by decide)⟩
  have loc := extra_restored_buffer entry scope permissions long
  have packed : back.reg 18#5 + BitVec.ofNat 64 j =
      back.reg 18#5 + BitVec.ofNat 64 (8 * (j / 8)) + BitVec.ofNat 64 k.val := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (fun n : Nat => back.reg 18#5 + BitVec.ofNat 64 n) (by dsimp [k]; omega)
  have result := Crypto.HMACSHA256.ARM64.writeWords_byte back.mem (back.reg 18#5)
    (fun _ => (0#64 : Addr)) 14 (j / 8) k (by omega) (by decide)
  exact (congrArg (fun m : Arm64.Memory => m.read8 (buffer s + BitVec.ofNat 64 j)) (clearSecondBlock back).2).trans
    ((congrArg (fun p : Addr => (write (back.reg 18#5)).read8 (p + BitVec.ofNat 64 j)) loc.symm).trans
      ((congrArg (write (back.reg 18#5)).read8 packed).trans (result.trans (by simp))))

private theorem before_length (p : Addr) (j : Fin 112) :
    16 ≤ (p + BitVec.ofNat 64 j.val - (p + 112#64)).toNat := by
  have cancel (a b : Addr) : a + b - (a + 112#64) = b - 112#64 := by bv_omega
  rw [cancel]
  exact (show ∀ k : Fin 112, 16 ≤ (BitVec.ofNat 64 k.val - 112#64).toNat by decide +kernel) j

private theorem assembled_last_octets (s ready width core : CPU) (input : Input)
    (address : core.reg 11#5 = buffer s)
    (bufferAt : ready.reg 18#5 = buffer s)
    (stored : LengthResult ready width input.count)
    (hold : ∀ j < 128, core.mem.cells (buffer s + BitVec.ofNat 64 j) = width.mem.cells (buffer s + BitVec.ofNat 64 j))
    (padded : Octets s input)
    (unchanged : input.count.toNat % 128 < 112 → ∀ j < 112,
      ready.mem.read8 (buffer s + BitVec.ofNat 64 j) = (chosen s input).mem.read8 (buffer s + BitVec.ofNat 64 j))
    (longZero : 112 ≤ input.count.toNat % 128 → ∀ j < 112, ready.mem.read8 (buffer s + BitVec.ofNat 64 j) = 0#8) :
    blockFromBytes core.mem (core.reg 11#5) = lastPadBlock (paddingWitness input) := by
  have preserve (j : Nat) (fit : j < 128) : core.mem.read8 (buffer s + BitVec.ofNat 64 j) =
      width.mem.read8 (buffer s + BitVec.ofNat 64 j) :=
    @read8_of_cell core.mem width.mem (buffer s + BitVec.ofNat 64 j) (hold j fit)
  have keep (j : Nat) (fit : j < 112) : core.mem.read8 (buffer s + BitVec.ofNat 64 j) =
      ready.mem.read8 (buffer s + BitVec.ofNat 64 j) := by
    have separation : 16 ≤ (buffer s + BitVec.ofNat 64 j - (ready.reg 18#5 + 112#64)).toNat := by
      rw [bufferAt]
      exact before_length (buffer s) ⟨j, fit⟩
    exact (preserve j (by omega)).trans (@read8_of_cell width.mem ready.mem _ (stored.outside _ separation))
  have source (j : Nat) (short : input.count.toNat % 128 < 112) (fits : j < 112) :
      core.mem.read8 (buffer s + BitVec.ofNat 64 j) = (chosen s input).mem.read8 (buffer s + BitVec.ofNat 64 j) :=
    (keep j fits).trans (unchanged short j fits)
  refine (congrArg (blockFromBytes core.mem) address).trans ?_
  apply lastPad_fromOctets
  · intro shortWitness
    have short : input.count.toNat % 128 < 112 := by simpa only [paddingWitness_size] using shortWitness
    refine ⟨?_, ?_, ?_⟩
    · intro j fits
      have bound : j < input.count.toNat % 128 := by simpa only [paddingWitness_size] using fits
      have byte := (source j short (bound.trans short)).trans (padded.tail ⟨j, bound⟩)
      exact ((congrArg UInt8.ofBitVec byte).trans (UInt8.ofBitVec_toBitVec _)).trans (paddingWitness_tail input j bound).symm
    · rw [paddingWitness_size]
      exact (source _ short short).trans padded.marker
    · intro j after fits
      exact (source j short fits).trans (padded.zeros j (by simpa only [paddingWitness_size] using after) (by omega))
  · intro long j fits
    have rest : 112 ≤ input.count.toNat % 128 := by simpa only [paddingWitness_size] using long
    exact (keep j fits).trans (longZero rest j fits)
  · intro i
    have loc : ready.reg 18#5 + 112#64 + BitVec.ofNat 64 i.val = buffer s + BitVec.ofNat 64 (112 + i.val) := by
      rw [bufferAt, BitVec.add_assoc, ← show BitVec.ofNat 64 112 = 112#64 from rfl, ← BitVec.ofNat_add]
    have actual := (preserve (112 + i.val) (by omega)).trans
      ((congrArg width.mem.read8 loc).symm.trans (stored.written i))
    rw [paddingWitness_size]
    exact (congrArg UInt8.ofBitVec actual).trans (UInt8.ofBitVec_toBitVec _)

private theorem final_kept_octet {base s input} (entry : BorrowEntry base s input) (scope : BorrowScope)
    (permissions : ScopedPermissions scope s.mem) (j : Nat) (fit : j < 128) :
    (lastEntry (lengthReady s input)).mem.cells (buffer s + BitVec.ofNat 64 j) =
      (writeEncodedLength (lengthReady s input)).mem.cells (buffer s + BitVec.ofNat 64 j) :=
  last_keeps_sealed entry scope permissions (buffer s + BitVec.ofNat 64 j)
    (buffer_in_context entry.toMarkerEntry j fit)

private theorem short_octet (s : CPU) (input : Input) (short : input.count.toNat % 128 < 112) (j : Nat) :
    (lengthReady s input).mem.read8 (buffer s + BitVec.ofNat 64 j) =
      (chosen s input).mem.read8 (buffer s + BitVec.ofNat 64 j) :=
  congrArg (fun u : CPU => u.mem.read8 (buffer s + BitVec.ofNat 64 j))
    (show lengthReady s input = chosen s input from if_pos short)

private theorem long_octet {base s input} (entry : BorrowEntry base s input) (scope : BorrowScope)
    (permissions : ScopedPermissions scope s.mem) (rest : 112 ≤ input.count.toNat % 128) (j : Nat) (fit : j < 112) :
    (lengthReady s input).mem.read8 (buffer s + BitVec.ofNat 64 j) = 0#8 :=
  (congrArg (fun u : CPU => u.mem.read8 (buffer s + BitVec.ofNat 64 j))
    (show lengthReady s input = extraCleared (chosen s input) from if_neg (Nat.not_lt_of_ge rest))).trans
      (cleared_octet entry scope permissions rest j fit)

set_option maxRecDepth 16384 in
theorem last_octets {base s input} (entry : BorrowEntry base s input) (scope : BorrowScope)
    (permissions : ScopedPermissions scope s.mem) (tail : TailLoaded s input) :
    let core := lastEntry (lengthReady s input)
    blockFromBytes core.mem (core.reg 11#5) = lastPadBlock (paddingWitness input) :=
  assembled_last_octets s (lengthReady s input) (writeEncodedLength (lengthReady s input))
    (lastEntry (lengthReady s input)) input (last_dispatch entry scope permissions).site.data
    (length_geometry entry scope permissions).buffer
    (writeEncodedLength_result (lengthReady s input) input.count (length_count entry scope permissions))
    (final_kept_octet entry scope permissions) (selected_octets entry.toPaddingEntry tail)
    (fun short j _ => short_octet s input short j)
    (long_octet entry scope permissions)

end Crypto.SHA512Final.RISCV64
