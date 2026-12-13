import Proofs.Ed25519Verify.RISCV64HashStage

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.ARM64.Imported (read8_of_cell)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def signatureR (root : CPU) := fieldAt root (root.reg 12#5)
def publicKeyBytes (root : CPU) := fieldAt root (root.reg 10#5)
def hashPrefix (root : CPU) : ByteArray := ⟨(signatureR root ++ publicKeyBytes root).toArray⟩

theorem hashPrefix_width (root : CPU) : (hashPrefix root).size = 64 := by
  change ((signatureR root ++ publicKeyBytes root).toArray).size = 64
  rw [Vector.size_toArray]

private theorem vectorOctet {n : Nat} (data : Vector UInt8 n) (i : Fin n) :
    (ByteArray.mk data.toArray)[i.val]! = data[i.val] := by
  have fit : i.val < (ByteArray.mk data.toArray).size := by
    change i.val < data.toArray.size
    rw [Vector.size_toArray]
    exact i.isLt
  have bound := getElem!_pos (ByteArray.mk data.toArray) (i.val : Nat) fit
  rw [bound, ByteArray.getElem_eq_getElem_data, Vector.getElem_toArray]

structure PrefixCopied (root s : CPU) : Prop where
  r : fieldAt s (s.reg 2#5 + 480#64) = signatureR root
  key : fieldAt s (s.reg 2#5 + 512#64) = publicKeyBytes root

attribute [local irreducible] fieldAt in
theorem PrefixCopied.at_register {root s : CPU} (copied : PrefixCopied root s)
    (ptr : s.reg 10#5 = s.reg 2#5 + 480#64) :
    ∀ i : Fin (hashPrefix root).size, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 i.val) =
      (hashPrefix root)[i.val]!.toBitVec := by
  intro i
  have fit : i.val < 64 := by rw [← hashPrefix_width root]; exact i.isLt
  have elem : (hashPrefix root)[i.val]! = (signatureR root ++ publicKeyBytes root)[i.val] := by
    exact vectorOctet (signatureR root ++ publicKeyBytes root) ⟨i.val, fit⟩
  rw [ptr, elem]
  by_cases h : i.val < 32
  · rw [Vector.getElem_append_left h, ← copied.r]
    exact ((congrArg UInt8.toBitVec (field_byte s _ ⟨i.val, h⟩)).trans (UInt8.toBitVec_ofBitVec _)).symm
  · have rest : i.val - 32 < 32 := by omega
    rw [Vector.getElem_append_right fit (by omega : 32 ≤ i.val), ← copied.key]
    have addr : s.reg 2#5 + 480#64 + BitVec.ofNat 64 i.val =
        s.reg 2#5 + 512#64 + BitVec.ofNat 64 (i.val - 32) := by
      have sum : 32 + (i.val - 32) = i.val := by omega
      have expand := (congrArg (BitVec.ofNat 64) sum).symm.trans (BitVec.ofNat_add _ _)
      rw [show BitVec.ofNat 64 i.val = _ from expand, ← BitVec.add_assoc, BitVec.add_assoc (s.reg 2#5)]
      rfl
    rw [addr]
    exact ((congrArg UInt8.toBitVec (field_byte s _ ⟨i.val - 32, rest⟩)).trans (UInt8.toBitVec_ofBitVec _)).symm

attribute [local irreducible] fieldAt in
theorem WorkCursor.copyHashPrefix {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s} (c : WorkCursor q env tick m begin ev now s)
    (pc : s.pc = base + 152#64) (board : ScalarBoard now) :
    ∃ midMachine next mid out,
      WorkCursor q env tick m begin
        (ev ++ observePolyCode CopyBlock.r.code s ++ observePolyCode CopyBlock.a.code mid) next out ∧
      Progress (workScope root scope) env tick m begin (ev ++ observePolyCode CopyBlock.r.code s) midMachine mid ∧
      Locals root mid ∧ mid.pc = base + 176#64 ∧
      out.pc = base + 208#64 ∧ out.reg 28#5 = s.reg 28#5 ∧ PrefixCopied root out ∧
      (∀ p, (workScope root scope).protected p →
        ¬(regionSlice (rootFrame root) 1760 32).Contains p →
        ¬(regionSlice (rootFrame root) 1792 32).Contains p → out.mem.cells p = s.mem.cells p) := by
  obtain ⟨midMachine, mid, left, pcM, tableM, bytesR, frameR, _⟩ :=
    c.prefixCopy .r (.inl rfl) pc board
  have nextPC : mid.pc = base + 176#64 := by rw [pcM, pc, BitVec.add_assoc]; rfl
  obtain ⟨next, out, final, outPC, table, bytesA, frame, _⟩ :=
    left.prefixCopy .a (.inr rfl) nextPC (board.of_system (fun r h => (left.run.system r h).trans ((c.run.system r h).symm)))
  have outStart : out.pc = base + 208#64 := by rw [outPC, nextPC, BitVec.add_assoc]; rfl
  have sameMid : mid.reg 2#5 = s.reg 2#5 := left.locals.1.trans c.locals.1.symm
  have sameOut : out.reg 2#5 = mid.reg 2#5 := final.locals.1.trans left.locals.1.symm
  have firstField : fieldAt out (out.reg 2#5 + 480#64) = signatureR root := by
    have lo : (⟨out.reg 2#5 + 480#64, 32⟩ : Region) = regionSlice (rootFrame root) 1760 32 := by
      exact (slotSlice final.locals.1 480 32).symm
    have hi : (⟨CopyBlock.a.copy.to mid, 32⟩ : Region) = regionSlice (rootFrame root) 1792 32 := by
      exact (slotSlice left.locals.1 512 32).symm
    have rRAM : RAMWindow (out.reg 2#5 + 480#64) 32 := by
      change RAMWindow (⟨out.reg 2#5 + 480#64, 32⟩ : Region).base 32
      rw [lo]
      exact c.stack.ram.offset (by decide) (by decide)
    have address : out.reg 2#5 + 480#64 = s.reg 2#5 + 480#64 := by rw [sameOut, sameMid]
    have bytesR' : fieldAt mid (out.reg 2#5 + 480#64) = signatureR root := by
      rw [address]
      change fieldAt mid (s.reg 2#5 + 480#64) = fieldAt root (root.reg 12#5)
      change fieldAt mid (s.reg 2#5 + 480#64) = fieldAt root (s.reg 18#5 + 0#64) at bytesR
      rw [BitVec.add_zero, c.locals.2.2.2.1] at bytesR
      exact bytesR
    refine Eq.trans ?_ bytesR'
    apply Crypto.Ed25519.PointEncode.RISCV64.heldField (region := ⟨out.reg 2#5 + 480#64, 32⟩)
      rRAM.noWrap rfl
    intro p hp
    apply frame p
    · apply q.holdsWork
      exact Crypto.HMACSHA256.regionSlice_inside _ 1760 32 c.stack.ram.noWrap (by change _ ≤ 2000; decide) p (lo ▸ hp)
    · intro hit
      exact regionSlices_disjoint _ 1760 32 1792 32 c.stack.ram.noWrap (by decide) (by change _ ≤ 2000; decide)
        p ⟨lo ▸ hp, hi ▸ hit⟩
  have secondField : fieldAt out (out.reg 2#5 + 512#64) = publicKeyBytes root := by
    rw [sameOut]
    change fieldAt out (mid.reg 2#5 + 512#64) = fieldAt root (mid.reg 8#5 + 0#64) at bytesA
    rw [BitVec.add_zero, left.locals.2.1] at bytesA
    exact bytesA
  refine ⟨midMachine, next, mid, out, final, left.run, left.locals, nextPC, outStart, table.trans tableM,
    ⟨firstField, secondField⟩, ?_⟩
  intro p held noR noA
  have destR : (⟨CopyBlock.r.copy.to s, 32⟩ : Region) = regionSlice (rootFrame root) 1760 32 :=
    (slotSlice c.locals.1 480 32).symm
  have destA : (⟨CopyBlock.a.copy.to mid, 32⟩ : Region) = regionSlice (rootFrame root) 1792 32 :=
    (slotSlice left.locals.1 512 32).symm
  exact (frame p held (fun h => noA (destA ▸ h))).trans (frameR p held (fun h => noR (destR ▸ h)))

end Crypto.Ed25519.Verify.RISCV64
