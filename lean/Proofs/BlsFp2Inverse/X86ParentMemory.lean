import Proofs.BlsFp2Inverse.X86Return
import Proofs.HMACSHA256.X86FrameMemory

namespace Crypto.BlsFp2Inverse.X86_64

set_option maxRecDepth 10000
set_option maxHeartbeats 3200000

open X86 Crypto.Baseline

variable {fast : Bool}
open Crypto.X86_64 (byteView byteView_read64 savedReg)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory frame_saved_memory frame_saved_outside
  frame_saved_word)

def savedFrame (s : Cpu) : Region := regionSlice (frame s) 1112 48

theorem saved_base (s : Cpu) : (savedFrame s).base = savedBase s := by
  unfold savedFrame frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem saved_valid {base : Val} (c : Invocation fast base) : (savedFrame c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1112 + 48 ≤ 1160; decide)

theorem saved_inside {base : Val} (c : Invocation fast base) (p : Val) :
    (savedFrame c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1112 + 48 ≤ 1160; decide) p

theorem pushed_outside {base : Val} (c : Invocation fast base) (p : Val)
    (outside : ¬(savedFrame c.cpu).Contains p) :
    (pushedMemory c.cpu 6).read p = c.cpu.mem.read p := by
  have away := caller_outside_delta _ (saved_valid c) p outside
  rw [saved_base] at away
  have unchanged := frame_saved_outside .entry c.cpu p away
  rwa [frame_saved_memory] at unchanged

theorem load_initial {base : Val} (c : Invocation fast base) (slot : Slot) (known : slot.tracked)
    (off : (slot.storage (layout c.cpu)).Disjoint (frame c.cpu)) :
    Crypto.BlsFpMul.X86_64.readLimbs (pushedMemory c.cpu 6) (slot.area (layout c.cpu)).base =
      Crypto.BlsFpMul.X86_64.readLimbs c.cpu.mem (slot.area (layout c.cpu)).base :=
  Crypto.BlsFpInverse.X86_64.Standard.limbs_kept _ _ _ (slot_valid (valid_layout c) slot known)
    (by rw [slot_bytes]) (fun p hit => pushed_outside c p (fun spilled =>
      off p ⟨slot_inside (valid_layout c) slot known p hit, saved_inside c p spilled⟩))

theorem start_return_words {base : Val} (c : Invocation fast base) :
    ReturnWords c.cpu (Crypto.ChaCha20.X86_64.execute enter c.cpu) := by
  have state := enter_effect c.cpu c.live
  constructor
  · have untouched := read_word_of_agreement c.cpu.mem (pushedMemory c.cpu 6) (incomingReturn c.cpu)
      c.linkValid (fun p link => pushed_outside c p
        (fun saved => c.noLinkWrite p (.inr (saved_inside c p saved)) link)) 0 (by change 0 + 8 ≤ 8; decide)
    rw [state.memory]
    simpa only [incomingReturn, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using untouched
  · intro i
    rw [state.memory]
    have word := frame_saved_word .entry c.cpu i
    rw [frame_saved_memory] at word
    exact word

theorem dst_inside {base : Val} (c : Invocation fast base) (site : Site) (p : Val)
    (hit : (site.destination.area (layout c.cpu)).Contains p) : (scope fast base c.cpu).exclusive p := by
  have inside := slot_inside (valid_layout c) _ (tracked_destination site) p hit
  cases site
  case squareReal => exact .inr (temporary_inside c p inside)
  case squareImag => exact .inr (temporary_inside c p inside)
  case invertNorm => exact .inr (temporary_inside c p inside)
  case imagMagnitude => exact .inr (temporary_inside c p inside)
  all_goals exact .inl inside

theorem stage_saved {base : Val} {c : Invocation fast base} {site : Site} {s t : Cpu}
    (stage : Stage c site s t) (p : Val) (saved : (savedFrame c.cpu).Contains p) :
    t.mem.read p = s.mem.read p := by
  have noSpill : ¬(nestedFrame c.cpu).Contains p := fun h =>
    regionSlices_disjoint _ 0 1008 1112 48 (frame_valid c) (by decide)
      (by change 1112 + 48 ≤ 1160; decide) p ⟨h, saved⟩
  have noDst : ¬(site.destination.area (layout c.cpu)).Contains p := by
    intro hit
    have inside := slot_inside (valid_layout c) _ (tracked_destination site) p hit
    cases site
    case squareReal =>
      change (temporaryArea (layout c.cpu)).Contains p at inside
      rw [temporary_slice] at inside
      exact regionSlices_disjoint _ 1008 96 1112 48 (frame_valid c) (by decide)
        (by change 1112 + 48 ≤ 1160; decide) p ⟨inside, saved⟩
    case squareImag =>
      change (temporaryArea (layout c.cpu)).Contains p at inside
      rw [temporary_slice] at inside
      exact regionSlices_disjoint _ 1008 96 1112 48 (frame_valid c) (by decide)
        (by change 1112 + 48 ≤ 1160; decide) p ⟨inside, saved⟩
    case invertNorm =>
      change (temporaryArea (layout c.cpu)).Contains p at inside
      rw [temporary_slice] at inside
      exact regionSlices_disjoint _ 1008 96 1112 48 (frame_valid c) (by decide)
        (by change 1112 + 48 ≤ 1160; decide) p ⟨inside, saved⟩
    case imagMagnitude =>
      change (temporaryArea (layout c.cpu)).Contains p at inside
      rw [temporary_slice] at inside
      exact regionSlices_disjoint _ 1008 96 1112 48 (frame_valid c) (by decide)
        (by change 1112 + 48 ≤ 1160; decide) p ⟨inside, saved⟩
    all_goals exact c.outputStack p ⟨inside, saved_inside c p saved⟩
  exact Crypto.ARM64.Imported.read8_of_cell p (stage.transaction.frame p noDst noSpill)

theorem transition_return_words {base : Val} {c : Invocation fast base} {site : Site} {s t : Cpu}
    (stage : Stage c site s t) (earlier : ReturnWords c.cpu s) : ReturnWords c.cpu t := by
  constructor
  · have unchanged := read_word_of_agreement s.mem t.mem (incomingReturn c.cpu) c.linkValid
      (fun p link => Crypto.ARM64.Imported.read8_of_cell p (stage.transaction.frame p
        (fun hit => c.noLinkWrite p (dst_inside c site p hit) link)
        (fun hit => c.noLinkWrite p (.inr (nestedFrame_inside c p hit)) link)))
      0 (by change 0 + 8 ≤ 8; decide)
    rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at unchanged
    change t.mem.readSize .q (c.cpu.regs.get .rsp) = s.mem.readSize .q (c.cpu.regs.get .rsp) at unchanged
    exact unchanged.trans earlier.link
  · intro i
    have same := read_word_of_agreement s.mem t.mem (savedFrame c.cpu) (saved_valid c)
      (stage_saved stage) (savedOffset i) (by
        have h := i.isLt
        change 8 * (5 - i.val) + 8 ≤ 48
        omega)
    rw [saved_base] at same
    exact same.trans (earlier.saved i)

end Crypto.BlsFp2Inverse.X86_64
