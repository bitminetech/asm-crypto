import Proofs.SHA512OneShot.RISCV64CallerGrants
import Proofs.SHA512OneShot.RISCV64UpdateAdmission

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (Addr)
open Crypto.Baseline (Region)
open Crypto.SHA512Block.RISCV64 (SeedWrapperInitMemory SeedWrapperInitialization wrapperIV wrapperFrame
  seedWrapperInitialization_fromMemory)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Keccak256 (logical_read_one)
open Crypto.SHA512SeedImage.RISCV64 (entry init)

set_option maxRecDepth 8192 in
theorem wrapperInitMemory_fromCaller {base : Addr} (call : Invocation base) :
    SeedWrapperInitMemory call.view := by
  have pc : call.view.pc = base := call.caller.pc
  have frame : wrapperFrame call.view = regionSlice call.memory.frame 864 320 := by
    unfold wrapperFrame regionSlice Crypto.Poly1305.RISCV64.reservedStack
    change (⟨call.cpu.reg 2#5 - 320#64, 320⟩ : Region) =
      ⟨call.cpu.reg 2#5 - 1184#64 + 864#64, 320⟩
    congr 1
    rw [show (1184#64 : Addr) = 320#64 + 864#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have iv : wrapperIV call.view = regionSlice call.memory.image 2880 64 := by
    unfold wrapperIV
    rw [pc]
    rfl
  have frameValid : (wrapperFrame call.view).Valid := frame.symm ▸
    regionSlice_valid _ 864 320 call.caller.memory.frameValid (by change 864 + 320 ≤ 1184; decide)
  have ivValid : (wrapperIV call.view).Valid := iv.symm ▸
    regionSlice_valid _ 2880 64 call.caller.memory.imageValid (by change 2880 + 64 ≤ 2944; decide)
  have frameInside : ∀ p, (wrapperFrame call.view).Contains p → call.memory.frame.Contains p := by
    rw [frame]
    exact regionSlice_inside _ 864 320 call.caller.memory.frameValid (by change 864 + 320 ≤ 1184; decide)
  have ivInside : ∀ p, (wrapperIV call.view).Contains p → call.memory.image.Contains p := by
    rw [iv]
    exact regionSlice_inside _ 2880 64 call.caller.memory.imageValid (by change 2880 + 64 ≤ 2944; decide)
  refine ⟨?_, ?_, pc.symm ▸ call.caller.imageAligned, call.caller.stackAligned, frameValid, ?_, ?_,
    ivValid, ?_, ?_, ?_, ?_⟩
  · rw [pc]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      (call.codeSlice entry 0 88 (by decide) (by decide) (by decide +kernel)
        (by simpa using call.caller.code.entryCode))
  · rw [pc]
    exact call.codeSlice init 96 82 (by decide) (by decide) (by decide +kernel) call.caller.code.initCode
  · exact call.spanRAM _ frameValid (by change 0 < 320; decide) (fun p inside => .inr (.inr (frameInside p inside)))
  · exact call.spanWrite _ frameValid (fun p inside => .inr (frameInside p inside))
  · rw [iv]
    exact call.imageWindow.offset (k := 2880) (size := 64) (by decide) (by decide)
  · intro j hj
    exact logical_read_one call.caller.memory (.inr (.inr (.inr
      (ivInside _ (caller_region_contains_offset _ ivValid j hj)))))
  · intro k
    unfold wrapperIV
    rw [pc]
    exact callerIVByte call k
  · intro p both
    exact call.caller.memory.frameImage p ⟨frameInside p both.1, ivInside p both.2⟩

def wrapperInitSail_fromCaller {base : Addr} (call : Invocation base) :
    SeedWrapperInitialization call.view :=
  seedWrapperInitialization_fromMemory call.view (wrapperInitMemory_fromCaller call)

end Crypto.SHA512OneShot.RISCV64
