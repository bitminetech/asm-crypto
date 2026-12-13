import Proofs.Ed25519Verify.ARM64TransferSchedule
import Proofs.Ed25519Verify.ARM64HashAdmission

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open Crypto.Ed25519.Sign.ARM64 (Schedule)
open Crypto.Ed25519.PointDecode.ARM64 (rawEncoding inputArea)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint stackRegion_valid)

def signatureR (root : State) := fieldAt root (root.readReg64 .x2)
def signatureS (root : State) := fieldAt root (root.readReg64 .x2 + 32#64)
def hashPrefix (root : State) : ByteArray := ⟨(signatureR root ++ rawEncoding root).toArray⟩

private theorem prefixWidth (root : State) : (hashPrefix root).size = 64 := by
  change ((signatureR root ++ rawEncoding root).toArray).size = 64
  rw [Vector.size_toArray]

structure PrefixCopied (root state : State) : Prop where
  r : fieldAt state (state.sp + 448#64) = signatureR root
  a : fieldAt state (state.sp + 480#64) = rawEncoding root

private theorem vectorOctet {n : Nat} (data : Vector UInt8 n) (i : Fin n) :
    (ByteArray.mk data.toArray)[i.val]! = data[i.val] := by
  have fit : i.val < (ByteArray.mk data.toArray).size := by
    change i.val < data.toArray.size
    rw [Vector.size_toArray]
    exact i.isLt
  have bound := getElem!_pos (ByteArray.mk data.toArray) (i.val : Nat) fit
  rw [bound, ByteArray.getElem_eq_getElem_data, Vector.getElem_toArray]

attribute [local irreducible] signatureR rawEncoding in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem PrefixCopied.at_register {root state : State} (loaded : PrefixCopied root state)
    (arg : state.readReg64 .x0 = state.sp + 448#64) : PrefixAt state (hashPrefix root) := by
  refine ⟨prefixWidth root, ?_⟩
  intro i
  have inRange : i.val < 64 := by rw [← prefixWidth root]; exact i.isLt
  have elem : (hashPrefix root)[i.val]! = (signatureR root ++ rawEncoding root)[i.val] := by
    unfold hashPrefix
    exact vectorOctet (signatureR root ++ rawEncoding root) ⟨i.val, inRange⟩
  rw [arg, elem]
  by_cases inR : i.val < 32
  · rw [Vector.getElem_append_left inR, ← loaded.r]
    exact (field_byte _ _ ⟨i.val, inR⟩).symm
  · have inA : i.val - 32 < 32 := by omega
    rw [Vector.getElem_append_right inRange (by omega : 32 ≤ i.val), ← loaded.a]
    have address : state.sp + 448#64 + BitVec.ofNat 64 i.val =
        state.sp + 480#64 + BitVec.ofNat 64 (i.val - 32) := by
      have plus : 32 + (i.val - 32) = i.val := by omega
      have expand : BitVec.ofNat 64 i.val = 32#64 + BitVec.ofNat 64 (i.val - 32) :=
        (congrArg (BitVec.ofNat 64) plus).symm.trans (BitVec.ofNat_add _ _)
      rw [expand, ← BitVec.add_assoc, BitVec.add_assoc state.sp]
      rfl
    rw [address]
    exact (field_byte _ _ ⟨i.val - 32, inA⟩).symm

def prefixTrace (base sp sig key : BitVec 64) : List InstructionObservation :=
  transferTrace (base + 112#64) sp sig (sp + 448#64) ++
  transferTrace (base + 128#64) sp key (sp + 480#64)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1300000 in
theorem prefix_scheduled {base scope root state text}
    (q : PreludeInput base scope root text) (cur : RootCursor base scope root state 112)
    (r : RootRead scope root ⟨root.readReg64 .x2, 32⟩)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) (fpcr : BitVec 32) :
    ∃ out, Schedule env tick ⟨state, fpcr⟩
      (prefixTrace base state.sp (root.readReg64 .x2) (root.readReg64 .x0)) ⟨out, fpcr⟩ ∧
      RootCursor base scope root out 144 ∧ PrefixCopied root out ∧
      (∀ p, scope.protected p → ¬(⟨state.sp + 448#64, 64⟩ : Region).Contains p →
        out.mem.cells p = state.mem.cells p) := by
  have rAddr : state.readReg64 (FieldTransfer.srcReg .r) = root.readReg64 .x2 := cur.registers.2.2.1
  have a : RootRead scope root (inputArea root) := ⟨q.keyValid, q.keyOwned, q.keyApart, q.keyRead⟩
  obtain ⟨mid, rp, rc, copiedR, frameR⟩ := transfer_scheduled .r cur q
    (rAddr.symm ▸ r.valid) (rAddr.symm ▸ r.owns) (rAddr.symm ▸ r.current cur) env tick fpcr
  have firstPC : state.pc = base + 112#64 := cur.pc
  have nextPC : mid.pc = base + 128#64 := rc.pc
  have sameSP : mid.sp = state.sp := rc.sp.trans cur.sp.symm
  have aAddr : mid.readReg64 (FieldTransfer.srcReg .a) = root.readReg64 .x0 := rc.registers.1
  rw [firstPC, rAddr] at rp
  obtain ⟨out, ap, ac, copiedA, frameA⟩ := transfer_scheduled .a rc q
    (aAddr.symm ▸ a.valid) (aAddr.symm ▸ a.owns) (aAddr.symm ▸ a.current rc)
      env (tick + (transferTrace (base + 112#64) state.sp (root.readReg64 .x2) (state.sp + 448#64)).length) fpcr
  rw [nextPC, aAddr, sameSP] at ap
  have outSp : out.sp = state.sp := ac.sp.trans cur.sp.symm
  have leftSlot : regionSlice (localFrame root.sp) 1664 32 = (⟨state.sp + 448#64, 32⟩ : Region) :=
    rootSlice cur.sp 448 32
  have rightSlot : regionSlice (localFrame root.sp) 1696 32 = (⟨mid.sp + 480#64, 32⟩ : Region) :=
    rootSlice rc.sp 480 32
  have rValues : fieldAt out (out.sp + 448#64) = signatureR root := by
    rw [outSp]
    refine (fieldOfBytes (t := mid) (q := state.sp + 448#64) ?_).trans ?_
    · intro i
      have addr := caller_region_contains_offset (⟨state.sp + 448#64, 32⟩ : Region)
        (leftSlot ▸ (cur.stack.slice 1664 32 (by decide)).1) i.val i.isLt
      have address : (regionSlice (localFrame root.sp) 1664 32).Contains
          (state.sp + 448#64 + BitVec.ofNat 64 i.val) := leftSlot ▸ addr
      have own := q.privateStack _ ((cur.stack.slice 1664 32 (by decide)).2.1 _ address)
      exact read8_of_cell _ (frameA _ (.inr own) (fun hit =>
        regionSlices_disjoint _ 1664 32 1696 32 (stackRegion_valid root.sp 1920 q.stack.space)
          (by decide) (by change 1696 + 32 ≤ 1920; decide) _ ⟨address, rightSlot ▸ hit⟩))
    · exact copiedR.trans (rAddr.symm ▸ r.field cur)
  have aValues : fieldAt out (out.sp + 480#64) = rawEncoding root := by
    rw [outSp, ← sameSP]
    exact copiedA.trans (aAddr.symm ▸ a.field rc)
  refine ⟨out, rp.append ap, ac, ⟨rValues, aValues⟩, ?_⟩
  intro p owned apart
  have whole : regionSlice (localFrame root.sp) 1664 64 = (⟨state.sp + 448#64, 64⟩ : Region) :=
    rootSlice cur.sp 448 64
  have valid : (⟨state.sp + 448#64, 64⟩ : Region).Valid := whole ▸ (cur.stack.slice 1664 64 (by decide)).1
  have left : regionSlice (⟨state.sp + 448#64, 64⟩ : Region) 0 32 = ⟨state.sp + 448#64, 32⟩ := by
    simp [regionSlice]
  have right : regionSlice (⟨state.sp + 448#64, 64⟩ : Region) 32 32 = ⟨mid.sp + 480#64, 32⟩ := by
    rw [sameSP, regionSlice, BitVec.add_assoc]
    rfl
  exact (frameA p owned (fun hit => apart (Crypto.HMACSHA256.regionSlice_inside _ 32 32 valid (by change 32 + 32 ≤ 64; decide) p (right ▸ hit)))).trans
    (frameR p owned (fun hit => apart (Crypto.HMACSHA256.regionSlice_inside _ 0 32 valid (by change 0 + 32 ≤ 64; decide) p (left ▸ hit))))

end Crypto.Ed25519.Verify.ARM64
