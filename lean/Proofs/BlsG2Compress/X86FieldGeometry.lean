import Proofs.BlsG2Compress.X86AfterAffine
import Proofs.BlsG2Compress.ChildEncoding

namespace Crypto.BlsG2Compress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid stackRegion_slice frame_base_end)
open Crypto.ARM64.Imported (address_reconstruct caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

local notation "mulBase" => Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase
local notation "bytesBase" => Crypto.BlsFpToBytes.X86_64.StandardCall.canonicalBase

theorem to_bytes_multiply (base : Val) :
    mulBase (bytesBase (Callee.toHigh.base base)) =
      Crypto.BlsFpInverse.X86_64.Standard.multiplyAt false (Crypto.BlsFp2Inverse.X86_64.inverseAt false (inverseAddress base)) := by
  change (base + BitVec.ofInt 64 x86ToBytesDelta) +
    BitVec.ofInt 64 Crypto.BlsFpToBytes.Standard.x86CanonicalDelta + BitVec.ofInt 64 Crypto.BlsFpCanonical.Standard.x86MulDelta =
    (base + BitVec.ofInt 64 x86AffineDelta) + BitVec.ofInt 64 Crypto.BlsG2Affine.x86InverseDelta +
    BitVec.ofInt 64 Crypto.BlsFp2Inverse.x86InverseDelta + BitVec.ofInt 64 Crypto.BlsFpInverse.Standard.x86PowDelta +
    BitVec.ofInt 64 Crypto.BlsFpPow.Standard.x86MulDelta
  simp only [BitVec.add_assoc]
  congr 1

theorem bytes_pool (base : Val) :
    Crypto.BlsFpToBytes.X86_64.StandardCall.constantsRegion (Callee.toHigh.base base) = modulusArea base := by
  unfold Crypto.BlsFpToBytes.X86_64.StandardCall.constantsRegion Crypto.BlsFpCanonical.X86_64.StandardCall.constantsRegion
    modulusArea Crypto.BlsFp2Inverse.X86_64.pool Crypto.BlsFpInverse.X86_64.Standard.poolArea Crypto.BlsFpPow.X86_64.Standard.poolArea
    Crypto.BlsFpMul.X86_64.StandardCall.poolRegion
  rw [to_bytes_multiply]
  rfl

theorem field_launch {base : Val} (c : Invocation base) {s : Cpu} {child : Callee}
    (cur : Cursor base c.cpu s (child.offset - child.argumentBytes)) :
    stack (entered child s) = stack c.cpu - 272#64 := by
  have en := enter_effect child base s cur.pc cur.live (c.childCanonical child)
  change (entered child s).regs.get .rsp = _
  rw [en.stack, show s.regs.get .rsp = _ from cur.stack, BitVec.sub_sub]
  rfl

theorem child_stack_aligned {base : Val} (c : Invocation base) {s : Cpu} {child : Callee}
    (cur : Cursor base c.cpu s (child.offset - child.argumentBytes)) :
    (stack (entered child s)).toNat % 16 = 8 := by
  have nat : (stack (entered child s)).toNat + 272 = (stack c.cpu).toNat := by
    rw [field_launch c cur]
    exact frame_base_end _ 272 (by have := c.stackAvailable; omega)
  have := c.stackAlign
  omega

theorem workspace_aligned {base : Val} (c : Invocation base) (offset : BitVec 64)
    (multiple : offset.toNat % 8 = 0) : (stack c.cpu - 264#64 + offset).toNat % 8 = 0 := by
  have room := c.stackAvailable
  have noWrap := frame_base_end (stack c.cpu) 264 (by omega)
  have aligned := c.stackAlign
  have baseAlign : (stack c.cpu - 264#64).toNat % 8 = 0 := by omega
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, baseAlign, multiple]

theorem image_exec_at {base : Val} (c : Invocation base) (r : Image) (p : Val)
    (held : (imageRegion base c.cpu r).Contains p) : canonical p = true ∧ c.authority.executable p := by
  let start := (imageRegion base c.cpu r).base
  let offset := (p - start).toNat
  have fits : offset < byteLength r.bytes := by
    have lower : start.toNat ≤ p.toNat := held.1
    have upper : p.toNat < start.toNat + byteLength r.bytes := held.2
    have bound := p.isLt
    change (p - start).toNat < _
    rw [BitVec.toNat_sub]
    have index : (2^64 - start.toNat + p.toNat) % 2^64 = p.toNat - start.toNat := by omega
    rw [index]
    omega
  have authority := (c.codeRights r).code offset fits
  change canonical (start + BitVec.ofNat 64 offset) = true ∧ c.authority.executable (start + BitVec.ofNat 64 offset) at authority
  rw [address_reconstruct start p] at authority
  exact authority

theorem nested_link_unchanged {base : Val} (c : Invocation base) {s : Cpu} {child : Callee}
    (cur : Cursor base c.cpu s (child.offset - child.argumentBytes)) (p : Val)
    (away : ¬(nestedLink c.cpu).Contains p) : (entered child s).mem.read p = s.mem.read p := by
  have move := enter_effect child base s cur.pc cur.live (c.childCanonical child)
  have address : s.regs.get .rsp - 8#64 = (nestedLink c.cpu).base := by
    rw [nested_link_eq, show s.regs.get .rsp = stack s from rfl, cur.stack, BitVec.sub_sub]
    rfl
  rw [move.memory, address]
  apply Crypto.X86_64.MemoryEffect.frame (.write .q (nestedLink c.cpu).base (child.resume base)) s.mem p
  rintro ⟨i, width, rfl⟩
  apply away
  exact caller_region_contains_offset _ (regionSlice_valid _ 1512 8 (frame_valid c)
    (by decide : 1512+8 ≤ 1784)) _ width

def spill (origin : Cpu) (size : Nat) : Region := regionSlice (frame origin) (1512 - size) size

theorem field_frame (origin : Cpu) (top : Val) (h : top = stack origin - 272#64) :
    (⟨top - 280#64, 288⟩ : Region) = regionSlice (frame origin) 1232 288 := by
  rw [h, BitVec.sub_sub, frame, stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem field_owned (origin : Cpu) (top : Val) (h : top = stack origin - 272#64) :
    (⟨top - 280#64, 280⟩ : Region) = spill origin 280 := by
  rw [h, BitVec.sub_sub, spill, frame, stackRegion_slice _ _ _ _ (by decide)]
  rfl

def affineWords (origin s : Cpu) : Crypto.BlsFp2Add.Element × Crypto.BlsFp2Add.Element :=
  (readCoordinate s (affineArea origin).base, readCoordinate s (affineY origin).base)

theorem affine_encoding {base : Val} {c : Invocation base} {s : Cpu} (front : AfterAffine c s) :
    let (x, y) := affineWords c.cpu s
    let p := Crypto.BlsG2Affine.decode (point c.cpu)
    Crypto.BlsG2Neg.ValidCoordinate x ∧ Crypto.BlsG2Neg.ValidCoordinate y ∧
      Crypto.BlsFpToBytes.reference x.c1 = (fieldBytes p.toAffine.1.c1).toList ∧
      Crypto.BlsFpToBytes.reference x.c0 = (fieldBytes p.toAffine.1.c0).toList ∧
      Crypto.BlsFp2SignBit.reference y.c0 y.c1 =
        BitVec.ofNat 64 (EthLib.Cryptography.Bls.Fp2.signBit p.toAffine.2).toNat := by
  apply affine_components
  simpa only [affineWords, readCoordinate, Crypto.BlsFp6MulV.representative,
    Crypto.BlsFpNeg.ofLE_words, coordinateValue] using front.pointValue

end Crypto.BlsG2Compress.X86_64
