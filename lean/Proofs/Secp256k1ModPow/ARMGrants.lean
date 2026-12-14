import Proofs.Secp256k1ModPow.ARMInvocation

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.P256.ModPow (encodeMont)
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_canRead writeWords_canWrite)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs)

namespace Invocation

variable {base : Word} (c : Invocation base)

theorem save_inside {p : Word} (member : (saveArea c.cpu).Contains p) : (stack c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.stackValid (by change 192 ≤ 192; exact Nat.le_refl _) p member

theorem read_after_save (p : Word) (width : Nat) (allow : c.cpu.mem.canRead p width = true) :
    (opened c.cpu).mem.canRead p width = true := by
  rw [c.open_frame.memory]
  exact writeWords_canRead _ _ _ _ _ _ allow

theorem write_after_save (p : Word) (width : Nat) :
    (opened c.cpu).mem.canWrite p width = c.cpu.mem.canWrite p width := by
  rw [c.open_frame.memory, frameMem, writeWords_canWrite]

theorem readBlock_after_save {p : Word} (grant : ReadBlock c.cpu.mem p) : ReadBlock (opened c.cpu).mem p :=
  ⟨c.read_after_save _ _ grant.first, c.read_after_save _ _ grant.second,
    c.read_after_save _ _ grant.third, c.read_after_save _ _ grant.fourth⟩

theorem writeBlock_after_save {p : Word} (grant : WriteBlock c.cpu.mem p) : WriteBlock (opened c.cpu).mem p := by
  constructor <;> rw [c.write_after_save] <;>
    first | exact grant.first | exact grant.second | exact grant.third | exact grant.fourth

theorem word_after_save {r : Region} (valid : r.Valid) (apart : (stack c.cpu).Disjoint r)
    (off : Nat) (fits : off + 8 ≤ r.bytes) :
    (opened c.cpu).mem.read64 (r.base + BitVec.ofNat 64 off) = c.cpu.mem.read64 (r.base + BitVec.ofNat 64 off) := by
  have disjoint : (saveArea c.cpu).Disjoint r := fun p both => apart p ⟨c.save_inside both.1, both.2⟩
  have kept := Crypto.BlsFp2Add.word_read_after_disjoint_writes c.cpu.mem (saveArea c.cpu) r
    (fun j => c.cpu.readReg64 (savedRegister j)) 12 (by change 96 ≤ 96; exact Nat.le_refl _) c.saveValid valid disjoint off fits
  rw [frame_base] at kept
  rw [c.open_frame.memory]
  exact kept

theorem limbs_after_save {r : Region} (valid : r.Valid) (apart : (stack c.cpu).Disjoint r)
    (off : Nat) (fits : off + 32 ≤ r.bytes) :
    readLimbs (opened c.cpu).mem (r.base + BitVec.ofNat 64 off) = readLimbs c.cpu.mem (r.base + BitVec.ofNat 64 off) := by
  have word (j : Nat) (within : j + 8 ≤ 32) :
      (opened c.cpu).mem.read64 (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
        c.cpu.mem.read64 (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.word_after_save valid apart (off + j) (by omega)
  have first := word 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at first
  unfold readLimbs
  rw [first, word 8 (by decide), word 16 (by decide), word 24 (by decide)]

private theorem localBase : baseRegion (opened c.cpu).sp = regionSlice (stack c.cpu) 0 32 := by
  change (⟨(opened c.cpu).sp, 32⟩ : Region) = ⟨c.cpu.sp - 192#64 + 0#64, 32⟩
  rw [c.open_frame.stack, BitVec.add_zero]

private theorem localAcc : accRegion (opened c.cpu).sp = regionSlice (stack c.cpu) 32 32 := by
  change (⟨(opened c.cpu).sp + 32#64, 32⟩ : Region) = ⟨c.cpu.sp - 192#64 + 32#64, 32⟩
  rw [c.open_frame.stack]

theorem localBase_in {p : Word} (hit : (baseRegion (opened c.cpu).sp).Contains p) : (stack c.cpu).Contains p := by
  rw [c.localBase] at hit
  exact regionSlice_inside _ _ _ c.stackValid (by change _ ≤ 192; decide) p hit

private theorem localAcc_in {p : Word} (hit : (accRegion (opened c.cpu).sp).Contains p) : (stack c.cpu).Contains p := by
  rw [c.localAcc] at hit
  exact regionSlice_inside _ _ _ c.stackValid (by change _ ≤ 192; decide) p hit

theorem open_layout : Layout (opened c.cpu).sp ((opened c.cpu).readReg64 .x20) ((opened c.cpu).readReg64 .x21) := by
  have exp : exponentRegion ((opened c.cpu).readReg64 .x20) = publicInput c.cpu := congrArg exponentRegion c.open_frame.exponent
  have table : tableRegion ((opened c.cpu).readReg64 .x21) = regionSlice (constants c.cpu) 0 40 := by
    unfold tableRegion regionSlice constants
    rw [c.open_frame.table, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have b : (baseRegion (opened c.cpu).sp).Valid := by
    rw [c.localBase]
    exact regionSlice_valid _ _ _ c.stackValid (by change _ ≤ 192; decide)
  have a : (accRegion (opened c.cpu).sp).Valid := by
    rw [c.localAcc]
    exact regionSlice_valid _ _ _ c.stackValid (by change _ ≤ 192; decide)
  have separate : (accRegion (opened c.cpu).sp).Disjoint (baseRegion (opened c.cpu).sp) := by
    rw [c.localAcc, c.localBase]
    intro p both
    exact regionSlices_disjoint _ 0 32 32 32 c.stackValid (by decide) (by change 64 ≤ 192; decide) p ⟨both.2, both.1⟩
  have tmp : squareRegion (opened c.cpu).sp = regionSlice (stack c.cpu) 64 32 := by
    change (⟨(opened c.cpu).sp + 64#64, 32⟩ : Region) = ⟨c.cpu.sp - 192#64 + 64#64, 32⟩
    rw [c.open_frame.stack]
  have inside := regionSlice_inside _ 64 32 c.stackValid (by change 96 ≤ 192; decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, b, a, exp.symm ▸ c.exponentValid, ?_, separate, ?_, ?_⟩
  · rw [tmp]
    exact regionSlice_valid _ 64 32 c.stackValid (by change 96 ≤ 192; decide)
  · rw [tmp, c.localBase]
    exact fun p h => regionSlices_disjoint _ 0 32 64 32 c.stackValid (by decide) (by change 96 ≤ 192; decide) p ⟨h.2,h.1⟩
  · rw [tmp, c.localAcc]
    exact fun p h => regionSlices_disjoint _ 32 32 64 32 c.stackValid (by decide) (by change 96 ≤ 192; decide) p ⟨h.2,h.1⟩
  · rw [tmp, exp]
    exact disjoint_subsets c.stackExponent inside (fun _ h => h)
  · rw [tmp, table]
    exact disjoint_subsets c.stackTable inside (regionSlice_inside _ 0 40 c.tableValid (by change 40 ≤ 104; decide))
  · rw [table]
    exact regionSlice_valid _ _ _ c.tableValid (by change 40 ≤ 104; decide)
  · rw [exp]
    exact disjoint_subsets c.stackExponent (fun _ h => c.localAcc_in h) (fun _ h => h)
  · rw [table]
    exact disjoint_subsets c.stackTable (fun _ h => c.localAcc_in h)
      (fun _ h => regionSlice_inside _ _ _ c.tableValid (by change 40 ≤ 104; decide) _ h)

end Invocation

end Crypto.Secp256k1.ModPow.ARM64
