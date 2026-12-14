import Proofs.AES128GCMAD.RISCVAesResources
import Proofs.AES128GCMAD.RISCVExpansionArgs
import Proofs.AES128CTR.RISCV64ExpandGeometry

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.Baseline
open Crypto.AES128GCMAE.RISCV64 (wrapperStack)
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint stackRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
set_option maxRecDepth 9500

open Crypto.AES128CTR.RISCV64 (ExpandRegions ExpandSeparation expandStackRegion expandInputRegion expandScheduleRegion)

theorem expansion_stack_region {base : Addr} (call : Invocation base) {s : CPU} (placed : PlacedExpansion call s) :
    expandStackRegion s = regionSlice (callStack call.cpu) 0 672 := by
  rw [expandStackRegion, placed.stack, workspace_address]
  change (⟨(callStack call.cpu).base + 672#64 - 672#64, 672⟩ : Region) = _
  rw [BitVec.add_sub_cancel]
  simp [regionSlice]

theorem expansion_schedule_region {base : Addr} (call : Invocation base) {s : CPU} (placed : PlacedExpansion call s) :
    expandScheduleRegion s = regionSlice (callStack call.cpu) 672 704 := by
  rw [expandScheduleRegion, placed.schedule, workspace_address]
  rfl

theorem workspace_nat {base : Addr} (call : Invocation base) :
    (wrapperStack call.cpu).toNat = (call.cpu.reg 2#5).toNat - 928 := by
  change (call.cpu.reg 2#5 - 928#64).toNat = _
  rw [BitVec.toNat_sub_of_le]
  · rfl
  · change 928 ≤ (call.cpu.reg 2#5).toNat
    have := call.stackAvailable
    omega

set_option maxRecDepth 10500 in
theorem expansion_geometry {base : Addr} (call : Invocation base) {s : CPU} {events : List (List Access)}
    (incoming : Serial base call.cpu events s) (placed : PlacedExpansion call s) :
    ExpandRegions (aesBase base) s ∧ ExpandSeparation (aesBase base) s := by
  have stack := expansion_stack_region call placed
  have schedule := expansion_schedule_region call placed
  have key : expandInputRegion s = keyBuffer call.cpu := by rw [expandInputRegion, placed.key]; rfl
  have constant : Crypto.AES128CTR.RISCV64.constantRegion (aesBase base) = constantRegion (aesBase base) := by
    simp [Crypto.AES128CTR.RISCV64.constantRegion, constantRegion, Crypto.AES128CTR.RISCV64.literalAddress]
  have avail : 672 ≤ (s.reg 2#5).toNat := by rw [placed.stack, workspace_nat call]; have := call.stackAvailable; omega
  have alignment : (s.reg 2#5).toNat % 16 = 0 := by rw [placed.stack]; exact workspace_aligned call
  have scheduleAlign : (s.reg 11#5).toNat % 8 = 0 := by rw [placed.schedule]; have := workspace_aligned call; omega
  have stackGeometry := stack_slot call 0 672 (by decide)
  have scheduleGeometry := stack_slot call 672 704 (by decide)
  have onStack (p : Addr) (hit : (expandStackRegion s).Contains p) : (callStack call.cpu).Contains p :=
    stackGeometry.2 p (stack ▸ hit)
  have onSchedule (p : Addr) (hit : (expandScheduleRegion s).Contains p) : (callStack call.cpu).Contains p :=
    scheduleGeometry.2 p (schedule ▸ hit)
  refine ⟨⟨avail, alignment, fun p h => incoming.keeps_read p 1 (call.stackAccess.bytes p (onStack p h)),
    fun p h => incoming.keeps_write p 1 (call.stackAccess.writes p (onStack p h)),
    key ▸ call.keyAccess.valid, placed.key ▸ call.keyAligned, fun p h => incoming.keeps_read p 1 (call.keyAccess.bytes p (key ▸ h)),
    schedule ▸ scheduleGeometry.1, scheduleAlign, fun p h => incoming.keeps_read p 1 (call.stackAccess.bytes p (onSchedule p h)),
    fun p h => incoming.keeps_write p 1 (call.stackAccess.writes p (onSchedule p h)),
    constant ▸ call.constantAccess.valid, constant ▸ call.constantAligned, fun p h => incoming.keeps_read p 1 (call.constantAccess.bytes p (constant ▸ h))⟩,
    ⟨?_, ?_, ?_, ?_⟩⟩
  · intro p both
    exact call.separate p (.inl (onStack p both.1)) (.inl (key ▸ both.2))
  · rw [stack, schedule]
    exact regionSlices_disjoint _ _ _ _ _ call.stackAccess.valid (by decide) (by change 672 + 704 ≤ 1600; decide)
  · intro p both
    exact call.separate p (.inl (onStack p both.1)) (.inr (.inr (.inr (.inr (.inr (.inr (.inl (constant ▸ both.2))))))))
  · intro p both
    exact call.separate p (.inl (onSchedule p both.1)) (.inr (.inr (.inr (.inr (.inr (.inr (.inl (constant ▸ both.2))))))))

theorem expansion_key {base : Addr} (call : Invocation base) {s : CPU} {events : List (List Access)}
    (incoming : Serial base call.cpu events s) (placed : PlacedExpansion call s) :
    ∀ i : Fin 16, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 i.val) = call.key[i].toBitVec := by
  intro i
  rw [placed.key]
  let p := call.cpu.reg 10#5 + BitVec.ofNat 64 i.val
  have present : (keyBuffer call.cpu).Contains p := caller_region_contains_offset _ call.keyAccess.valid i.val i.isLt
  have stable : ((call.cpu.mem.perm p).w && !(call.cpu.mem.perm p).x) = false := by
    apply Bool.eq_false_iff.mpr
    intro writable
    exact call.separate p (call.permissions.write p writable) (.inl present)
  exact (read8_of_cell p (incoming.keeps_unwritable p stable)).trans (call.keyEncoding i)

end Crypto.AES128GCMAD.RISCV64
