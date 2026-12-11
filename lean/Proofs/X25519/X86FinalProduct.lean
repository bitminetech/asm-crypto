import Proofs.X25519.X86InverseCall

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority loaded)
open Crypto.X25519.Invert (RepresentsInverse)
open Crypto.X25519.Mul (RepresentsProduct)
open Crypto.X25519.Invert.X86_64 (fullStack resultRegion)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (byteView)

theorem InverseCall.ready {base : Val} {authority : Authority} {s out : Cpu}
    (run : InverseCall base authority s out) (prep : CallEffect base inverseSite s)
    (before : WorkReady base authority s) : WorkReady base authority out := by
  have code {address : Val} {bytes : List (Array UInt8)}
      (loaded : loaded bytes address s) (rights : CodeAuthority bytes address authority) :
      Crypto.Poly1305.X86_64.loaded bytes address out :=
    run.body.keeps_code rights (called_code before.stack prep loaded rights)
  refine ⟨⟨code before.images.top before.images.topRights, before.images.topRights,
    fun job => code (before.images.bodies job) (before.images.bodyRights job), before.images.bodyRights,
    code before.images.swap before.images.swapRights, before.images.swapRights⟩, ?_, run.live⟩
  rw [run.stack]
  exact before.stack

theorem InverseCall.keeps_x2 {base : Val} {authority : Authority} {s out : Cpu}
    (run : InverseCall base authority s out) (prep : CallEffect base inverseSite s)
    (area : InverseArea authority (s.regs.get .rsp)) :
    fieldImage out .x2 = fieldImage s .x2 := by
  let localBase := s.regs.get .rsp
  let whole := inverseArea localBase
  let x2 := regionSlice whole 272 32
  have location : x2.base = localBase + BitVec.ofNat 64 Slot.x2.offset := by
    simp only [x2, whole, regionSlice, inverseArea, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have extent : x2.Valid := regionSlice_valid whole 272 32 area.valid (by change 304 ≤ 720; decide)
  have awayStack : (regionSlice whole 0 200).Disjoint x2 :=
    regionSlices_disjoint whole 0 200 272 32 area.valid (by decide) (by change 304 ≤ 720; decide)
  have awayResult : x2.Disjoint (regionSlice whole 688 32) :=
    regionSlices_disjoint whole 272 32 688 32 area.valid (by decide) (by change 720 ≤ 720; decide)
  have slices := inverse_slices prep
  have each (j : Nat) (fit : j < 32) :
      (byteView out.mem).cells (localBase + BitVec.ofNat 64 (Slot.x2.offset + j)) =
      (byteView (called inverseSite s).mem).cells (localBase + BitVec.ofNat 64 (Slot.x2.offset + j)) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← location]
    let p := x2.base + BitVec.ofNat 64 j
    have good := caller_region_contains_offset x2 extent j fit
    have same := run.bytes p (fun hit => awayStack p ⟨slices.stack ▸ hit, good⟩)
      (fun hit => awayResult p ⟨good, slices.output ▸ hit⟩)
    change some (none, out.mem.read p) = some (none, (called inverseSite s).mem.read p)
    rw [same]
  have preserved : ARM64.fieldImage (byteView out.mem) localBase .x2 =
      ARM64.fieldImage (byteView (called inverseSite s).mem) localBase .x2 :=
    congrArg Crypto.X25519.Add.Words.bytes (ARM64.slotWords_of_cells _ _ localBase .x2 each)
  unfold fieldImage
  rw [run.stack, preserved, prep.memory, call_word_outside]

def finalProductSite : Fin 24 := 23

set_option maxHeartbeats 2000000 in
theorem final_product {base : Val} {authority : Authority} {s afterInverse : Cpu}
    (inverse : InverseCall base authority s afterInverse) (prep : CallEffect base inverseSite s)
    (before : WorkReady base authority s) (area : InverseArea authority (s.regs.get .rsp)) :
    ∃ out, WorkResult base finalProductSite (.mul .d .x2 .temp) afterInverse out ∧
      (∃ events, WorkReplay base authority (.mul .d .x2 .temp) (called finalProductSite afterInverse) events out) ∧
      RepresentsProduct (fieldImage s .x2) (fieldImage afterInverse .temp) (fieldImage out .d) :=
  by
    have pc : afterInverse.rip = base + BitVec.ofNat 64 (prepareOffset finalProductSite) := inverse.pc
    obtain ⟨ran, path⟩ := invoke_work finalProductSite (.mul .d .x2 .temp) rfl pc (inverse.ready prep before)
    obtain ⟨bytes, field, memory⟩ := ran.output
    refine ⟨_, ran, path, ?_⟩
    rw [memory, ← inverse.keeps_x2 prep area]
    simpa only [FieldImage.store, Work.target, if_true] using field

end Crypto.X25519.Ladder.X86_64
