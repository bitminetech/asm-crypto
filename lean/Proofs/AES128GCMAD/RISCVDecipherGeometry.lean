import Proofs.AES128GCMAD.RISCVDecipherArgs
import Proofs.AES128GCMAD.RISCVPayload
import Proofs.AES128CTR.RISCV64CtrGeometry

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.Baseline
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR.RISCV64 (ctrXorPC ctrStackRegion ctrKeyRegion ctrCounterRegion ctrSourceRegion ctrTargetRegion
  CtrXorRegions CtrXorSeparation)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapperStack wrapperOutputCapacity)

structure PlacedDecipher {base : Addr} (call : Invocation base) (s : CPU) : Prop where
  pc : s.pc = ctrXorPC (aesBase base) 0
  link : s.reg 1#5 = wrapperPC base 0x26c
  stack : s.reg 2#5 = wrapperStack call.cpu
  keys : s.reg 10#5 = wrapperStack call.cpu
  counter : s.reg 11#5 = wrapperStack call.cpu + 800#64
  source : s.reg 12#5 = (ciphertextPayload call).base
  target : s.reg 13#5 = (plaintextPayload call).base
  count : (s.reg 14#5).toNat = call.sealed.bytes.size - 16
  mode : s.reg 15#5 = 1#64
  payload : s.reg 23#5 = (ciphertextPayload call).base
  work : WorkRegisters call s

theorem decipher_stack {base : Addr} (call : Invocation base) {s : CPU} (p : PlacedDecipher call s) :
    ctrStackRegion s = regionSlice (callStack call.cpu) 64 608 := by
  rw [ctrStackRegion, Crypto.HMACSHA256.stackRegion, p.stack, workspace_address]
  simp [regionSlice, BitVec.sub_eq_add_neg, BitVec.add_assoc]

set_option maxRecDepth 11000 in
theorem decipher_geometry {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (start : NativePath call call.cpu prior s) (placed : PlacedDecipher call s)
    (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat) :
    CtrXorRegions (aesBase base) s ∧ CtrXorSeparation (aesBase base) s := by
  have stack := decipher_stack call placed
  have key : ctrKeyRegion s = regionSlice (callStack call.cpu) 672 704 := by
    rw [ctrKeyRegion, placed.keys, workspace_address]; rfl
  have counter : ctrCounterRegion s = regionSlice (callStack call.cpu) 1472 16 := by
    rw [ctrCounterRegion, placed.counter, workspace_address, BitVec.add_assoc]; rfl
  have input : ctrSourceRegion s = ciphertextPayload call := by
    rw [ctrSourceRegion, placed.source, placed.count]; rfl
  have output : ctrTargetRegion s = plaintextPayload call := by
    rw [ctrTargetRegion, placed.target, placed.count]; rfl
  have st := stack_slot call 64 608 (by decide)
  have k := stack_slot call 672 704 (by decide)
  have n := stack_slot call 1472 16 (by decide)
  have src := ciphertext_payload_geometry call
  have dst := plaintext_payload_geometry call room
  have fit : 608 ≤ (s.reg 2#5).toNat := by rw [placed.stack, workspace_nat call]; have := call.stackAvailable; omega
  have srcAligned : (s.reg 12#5).toNat % 8 = 0 := by
    rw [placed.source]
    exact aligned_offset _ _ 8 (by decide) call.inputAligned call.inputLayout.2.1
  have dstAligned : (s.reg 13#5).toNat % 8 = 0 := by
    rw [placed.target]
    exact aligned_offset _ 24 8 (by decide) call.outputAligned (by decide)
  have keyAligned : (s.reg 10#5).toNat % 8 = 0 := by rw [placed.keys]; have := workspace_aligned call; omega
  have read (p : Addr) (hit : (callStack call.cpu).Contains p) := start.keeps_read p (call.stackAccess.bytes p hit)
  have write (p : Addr) (hit : (callStack call.cpu).Contains p) := start.keeps_write p (call.stackAccess.writes p hit)
  have constant : Crypto.AES128CTR.RISCV64.constantRegion (aesBase base) = constantRegion (aesBase base) := by
    simp [Crypto.AES128CTR.RISCV64.constantRegion, constantRegion, Crypto.AES128CTR.RISCV64.literalAddress]
  refine ⟨⟨fit, placed.stack ▸ workspace_aligned call, fun p h => read p (st.2 p (stack ▸ h)),
    fun p h => write p (st.2 p (stack ▸ h)), key ▸ k.1, keyAligned, fun p h => read p (k.2 p (key ▸ h)),
    counter ▸ n.1, fun p h => read p (n.2 p (counter ▸ h)), input ▸ src.1, srcAligned,
    fun p h => start.keeps_read p (call.inputAccess.bytes p (src.2 p (input ▸ h))), output ▸ dst.1, dstAligned,
    fun p h => start.keeps_write p (call.outputAccess.writes p (dst.2 p (output ▸ h))),
    Crypto.AES128CTR.RISCV64.bitslice_direction_permitted (aesBase base) s
      (constant ▸ call.constantAccess.valid) (constant ▸ call.constantAligned)
      (fun p h => start.keeps_read p (call.constantAccess.bytes p (constant ▸ h)))⟩, ?_⟩
  constructor
  · rw [stack, key]
    exact regionSlices_disjoint _ 64 608 672 704 call.stackAccess.valid (by decide) (by change 672 + 704 ≤ 1600; decide)
  · rw [stack, counter]
    exact regionSlices_disjoint _ 64 608 1472 16 call.stackAccess.valid (by decide) (by change 1472 + 16 ≤ 1600; decide)
  · intro p both
    exact call.separate p (.inl (st.2 p (stack ▸ both.1))) (.inr (.inr (.inl (src.2 p (input ▸ both.2)))))
  · intro p both
    exact call.stackOutput p ⟨st.2 p (stack ▸ both.1), dst.2 p (output ▸ both.2)⟩
  · intro p both
    exact call.separate p (.inr (dst.2 p (output ▸ both.2))) (.inr (.inr (.inl (src.2 p (input ▸ both.1)))))
  · intro p both
    exact call.stackOutput p ⟨k.2 p (key ▸ both.1), dst.2 p (output ▸ both.2)⟩

  · exact constant ▸ call.constantAccess.valid
  · intro p both
    exact call.separate p (.inl (st.2 p (stack ▸ both.1)))
      (.inr (.inr (.inr (.inr (.inr (.inr (.inl (constant ▸ both.2))))))))
  · intro p both
    exact call.separate p (.inr (dst.2 p (output ▸ both.1)))
      (.inr (.inr (.inr (.inr (.inr (.inr (.inl (constant ▸ both.2))))))))
  · exact ⟨fun i => (read8_of_cell _ (start.keeps_unwritable _ (call.constants.immutable i))).trans
      (call.constants.bytes i), fun i => by rw [start.keeps_permission]; exact call.constants.immutable i⟩

end Crypto.AES128GCMAD.RISCV64
