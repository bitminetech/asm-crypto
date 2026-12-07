import Proofs.SHA512Final.RISCV64Return
import Proofs.SHA512Final.ReferencePadding
import Proofs.SHA512Blocks.RISCV64OrdinaryLengthCount
import Proofs.SHA512OneShot.RISCV64PadBlock

namespace Crypto.SHA512Final.RISCV64

set_option backward.isDefEq.respectTransparency true

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (caller_enter_execution savedBase execute)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Block.RISCV64
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.SHA512Blocks.RISCV64 (Subcall outsideFrame localBase returned)
open Crypto.SHA512Blocks.RISCV64.Caller
open Crypto.SHA512OneShot.RISCV64 (padBlock padBlock_effect clearSecondBlock clearSetup clearPrefix)

def buffer (s : CPU) := s.reg 10#5 + 72#64

def TailLoaded (s : CPU) (input : Input) : Prop :=
  ∀ j : Fin (input.count.toNat % 128),
    s.mem.read8 (buffer s + BitVec.ofNat 64 j.val) = (input.tail.get j).toBitVec

def ChainLoaded (s : CPU) (input : Input) : Prop :=
  ∀ i : Fin 8, s.mem.read64 (s.reg 10#5 + BitVec.ofNat 64 (8 * i.val)) = input.chain.words.get i

theorem in_context {base s input} (entry : MarkerEntry base s input) (offset : Nat) (fit : offset < 200) :
    (context s).Contains (s.reg 10#5 + BitVec.ofNat 64 offset) :=
  caller_region_contains_offset _ entry.contextValid offset fit

theorem saved_keeps_context {base s input} (entry : MarkerEntry base s input) (p : Addr)
    (within : (context s).Contains p) :
    (seedFinalizeEntered s).mem.cells p = s.mem.cells p := by
  have distance := caller_outside_delta (saveRegion s) entry.savesValid p
    (fun overlap => entry.contextSaves p ⟨within, overlap⟩)
  have gap : 104 ≤ (p - savedBase s).toNat := (by decide : 104 ≤ 112).trans distance
  exact (congrArg (fun m : Arm64.Memory => m.cells p) (caller_enter_execution s 0).2.2).trans
    (writeWords_outside s.mem (savedBase s) (fun k => s.reg (frameSlot k).register) 13 p gap)

theorem padded_effect {base s input} (entry : PaddingEntry base s input) :
    Crypto.SHA512OneShot.RISCV64.PaddedBlock (seedFinalizeEntered s) (padDone s input) (input.count.toNat % 128) :=
  padBlock_effect (seedFinalizeEntered s) input.count (marker_count entry.toMarkerEntry)

theorem chosen_memory {base s input} (entry : PaddingEntry base s input) :
    (chosen s input).mem = (padDone s input).mem :=
  (chooseEffect _ input.count (padded_view entry).count).2.1

theorem padded_buffer (s : CPU) : seedBuffer (seedFinalizeEntered s) = buffer s :=
  congrArg (· + 72#64) (markGeometry s).2.1

theorem selected_keeps {base s input} (entry : PaddingEntry base s input) (p : Addr)
    (within : (context s).Contains p) (outside : 128 ≤ (p - buffer s).toNat) :
    (chosen s input).mem.cells p = s.mem.cells p :=
  (congrArg (fun m : Arm64.Memory => m.cells p) (chosen_memory entry)).trans
    (((padded_effect entry).outside p ((congrArg (fun q : Addr => 128 ≤ (p - q).toNat) (padded_buffer s)).mpr outside)).trans
      (saved_keeps_context entry.toMarkerEntry p within))

theorem count_slot_gap {base s input} (entry : BorrowEntry base s input) (p : Addr)
    (within : (context s).Contains p) : 8 ≤ (p - (s.reg 2#5 - 112#64 + 104#64)).toNat := by
  let piece := regionSlice (stackRegion s) 856 8
  have fits : 856 + 8 ≤ (stackRegion s).bytes := by change 856 + 8 ≤ 864; decide
  have gap := caller_outside_delta piece (regionSlice_valid _ _ _ entry.stackValid fits) p
    (fun h => entry.stateStack p ⟨within, regionSlice_inside _ _ _ entry.stackValid fits _ h⟩)
  have same (sp : Addr) : sp - 864#64 + 856#64 = sp - 112#64 + 104#64 := by bv_omega
  exact (congrArg (fun q : Addr => 8 ≤ (p - q).toNat) (same (s.reg 2#5))).mp gap

theorem dispatch_keeps {before ready core : Arm64.Memory} (p slot v : Addr)
    (wrote : core = ready.write64 slot v) (untouched : ready = before) (outside : 8 ≤ (p - slot).toNat) :
    core.cells p = before.cells p :=
  (congrArg (fun m : Arm64.Memory => m.cells p) wrote).trans
    ((preservesOtherWord ready slot v p outside).trans (congrArg (fun m : Arm64.Memory => m.cells p) untouched))

theorem extra_keeps_context {base s input} (entry : BorrowEntry base s input) (p : Addr)
    (within : (context s).Contains p) :
    (extraEntry (chosen s input)).mem.cells p = (chosen s input).mem.cells p := by
  let ready := extraBuffers (chosen s input)
  have prep := passBuffers_effect (chosen s input)
  have sp : ready.reg 2#5 = s.reg 2#5 - 112#64 := prep.2.1.trans (selection_view entry.toPaddingEntry).stack
  exact dispatch_keeps p _ _ (extraDispatch_effect ready).2.2.2.2.2.2 prep.2.2.2.2.2
    ((congrArg (fun q : Addr => 8 ≤ (p - (q + 104#64)).toNat) sp).mpr (count_slot_gap entry p within))

theorem extra_restored_buffer {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) (long : 112 ≤ input.count.toNat % 128) :
    (extraReturned (chosen s input)).reg 18#5 = buffer s :=
  (extra_borrow entry scope permissions long).abi.saved 3 |>.trans
    ((extraPreservedBuffer (chosen s input)).trans (selection_view entry.toPaddingEntry).buffer)

private theorem keep_clear_memory (old cleared : Arm64.Memory) (address p : Addr)
    (wrote : cleared = Crypto.HMACSHA256.ARM64.writeWords old address (fun _ => 0#64) 14)
    (outside : 112 ≤ (p - address).toNat) :
    cleared.cells p = old.cells p :=
  (congrArg (fun m : Arm64.Memory => m.cells p) wrote).trans
    (writeWords_outside old address (fun _ => 0#64) 14 p outside)

private theorem clear_cell (stage : CPU) (p : Addr)
    (outside : 112 ≤ (p - (extraReturned stage).reg 18#5).toNat) :
    (extraCleared stage).mem.cells p = (extraReturned stage).mem.cells p :=
  keep_clear_memory (extraReturned stage).mem (extraCleared stage).mem ((extraReturned stage).reg 18#5) p
    (clearSecondBlock (extraReturned stage)).2 outside

set_option maxRecDepth 16384 in
theorem clear_keeps {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) (long : 112 ≤ input.count.toNat % 128)
    (p : Addr) (outside : 112 ≤ (p - buffer s).toNat) :
    (extraCleared (chosen s input)).mem.cells p = (extraReturned (chosen s input)).mem.cells p := by
  let back := extraReturned (chosen s input)
  have loc := extra_restored_buffer entry scope permissions long
  have safe : 112 ≤ (p - back.reg 18#5).toNat := (congrArg (fun q : Addr => 112 ≤ (p - q).toNat) loc).mpr outside
  exact clear_cell (chosen s input) p safe

private theorem prepare_count_read (stage : CPU) (p : Addr)
    (keeps : ∀ j : Fin 8, (extraEntry stage).mem.cells (p + BitVec.ofNat 64 j.val) =
      stage.mem.cells (p + BitVec.ofNat 64 j.val)) :
    (extraEntry stage).mem.read64 p = stage.mem.read64 p :=
  @read64_eq_of_cells (extraEntry stage).mem stage.mem p keeps

private theorem compress_count_read (stage : CPU) (p : Addr) (sub : Subcall (extraEntry stage) 1#64)
    (frame : ∀ j : Fin 8, Crypto.SHA512Blocks.RISCV64.outsideFrame (extraEntry stage) (p + BitVec.ofNat 64 j.val))
    (hash : ∀ j : Fin 8, 64 ≤ (p + BitVec.ofNat 64 j.val - (extraEntry stage).reg 10#5).toNat) :
    (extraReturned stage).mem.read64 p = (extraEntry stage).mem.read64 p :=
  @read64_eq_of_cells (extraReturned stage).mem (extraEntry stage).mem p
    (fun j => @extraBorrowKeepsByte (extraEntry stage) (extraReturned stage) sub rfl _ (frame j) (hash j))

private theorem clear_count_read (stage : CPU) (p : Addr)
    (outside : ∀ j : Fin 8, 112 ≤ (p + BitVec.ofNat 64 j.val - (extraReturned stage).reg 18#5).toNat) :
    (extraCleared stage).mem.read64 p = (extraReturned stage).mem.read64 p :=
  @read64_eq_of_cells (extraCleared stage).mem (extraReturned stage).mem p
    (fun j => clear_cell stage _ (outside j))

private theorem join_count_results (s t u v : Arm64.Memory) (p : Addr)
    (h₁ : s.read64 p = t.read64 p) (h₂ : t.read64 p = u.read64 p) (h₃ : u.read64 p = v.read64 p) :
    s.read64 p = v.read64 p := h₁.trans (h₂.trans h₃)

private theorem count_gaps (s : CPU) (j : Fin 8) :
    let p := s.reg 10#5 + 64#64 + BitVec.ofNat 64 j.val
    64 ≤ (p - s.reg 10#5).toNat ∧ 112 ≤ (p - buffer s).toNat := by
  have cancel (a b c : Addr) : a + b - (a + c) = b - c := by bv_omega
  simp only [buffer, BitVec.add_assoc, cancel, show ∀ a b : Addr, a + b - a = b by intros; bv_omega]
  revert j
  decide +kernel

private def countAddr (s : CPU) := s.reg 10#5 + 64#64

private theorem countInContext {base s input} (entry : MarkerEntry base s input) (j : Fin 8) :
    (context s).Contains (countAddr s + BitVec.ofNat 64 j.val) := by
  unfold countAddr
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add]
  exact in_context entry _ (by omega)

private theorem countOutsideFrame {base root input core} (entry : BorrowEntry base root input)
    (site : BlocksSite base root core) (j : Fin 8) :
    Crypto.SHA512Blocks.RISCV64.outsideFrame core (countAddr root + BitVec.ofNat 64 j.val) := by
  have bounds : Crypto.SHA512Blocks.RISCV64.localBase core = (stackRegion root).base := by
    change core.reg 2#5 - 752#64 = root.reg 2#5 - 864#64
    rw [site.stack, BitVec.sub_sub]
    rfl
  unfold Crypto.SHA512Blocks.RISCV64.outsideFrame
  rw [bounds]
  exact (by decide : 752 ≤ 864).trans (caller_outside_delta _ entry.stackValid _
    (fun hit => entry.stateStack _ ⟨countInContext entry.toMarkerEntry j, hit⟩))

private theorem countOutsideHash {base root core} (site : BlocksSite base root core) (j : Fin 8) :
    64 ≤ (countAddr root + BitVec.ofNat 64 j.val - core.reg 10#5).toNat :=
  (congrArg (fun a : Addr => 64 ≤ (countAddr root + BitVec.ofNat 64 j.val - a).toNat) site.state).mpr
    (count_gaps root j).1

private theorem countOutsideClear {root back : CPU} (buf : back.reg 18#5 = buffer root) (j : Fin 8) :
    112 ≤ (countAddr root + BitVec.ofNat 64 j.val - back.reg 18#5).toNat :=
  (congrArg (fun a : Addr => 112 ≤ (countAddr root + BitVec.ofNat 64 j.val - a).toNat) buf).mpr
    (count_gaps root j).2

private theorem long_count_from_extra {base root input stage} (entry : BorrowEntry base root input)
    (same : stage = chosen root input) (site : BlocksSite base root (extraEntry stage))
    (sub : Subcall (extraEntry stage) 1#64) (buf : (extraReturned stage).reg 18#5 = buffer root) :
    (extraCleared stage).mem.read64 (countAddr root) = stage.mem.read64 (countAddr root) := by
  have prepared := prepare_count_read stage (countAddr root) (fun j =>
    same.symm ▸ extra_keeps_context entry _ (countInContext entry.toMarkerEntry j))
  exact join_count_results (extraCleared stage).mem (extraReturned stage).mem (extraEntry stage).mem stage.mem
    (countAddr root) (clear_count_read stage (countAddr root) (countOutsideClear buf))
    (compress_count_read stage (countAddr root) sub (countOutsideFrame entry site) (countOutsideHash site)) prepared

private abbrev long_count_word {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) (long : 112 ≤ input.count.toNat % 128) :=
  @long_count_from_extra base s input (chosen s input) entry rfl
    (extra_dispatch entry.toDispatchEntry scope permissions long).site
    (extra_borrow entry scope permissions long) (extra_restored_buffer entry scope permissions long)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3500000 in
theorem length_count {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    (lengthReady s input).mem.read64 ((lengthReady s input).reg 8#5 + 64#64) = input.count := by
  let here := lengthReady s input
  let chosen := chosen s input
  let p := s.reg 10#5 + 64#64
  have before := selection_view entry.toPaddingEntry
  have known : chosen.mem.read64 p = input.count :=
    (congrArg (fun a : Addr => chosen.mem.read64 (a + 64#64)) before.context).symm.trans before.count
  have geo := length_geometry entry scope permissions
  refine (congrArg (fun a : Addr => here.mem.read64 (a + 64#64)) geo.context).trans (Eq.trans ?_ known)
  by_cases short : input.count.toNat % 128 < 112
  · exact congrArg (fun u : CPU => u.mem.read64 p) (show here = chosen from if_pos short)
  · have long := Nat.le_of_not_gt short
    have same : here = extraCleared chosen := if_neg short
    have bytes : (extraCleared chosen).mem.read64 p = chosen.mem.read64 p :=
      long_count_word entry scope permissions long
    exact (congrArg (fun u : CPU => u.mem.read64 p) same).trans bytes

end Crypto.SHA512Final.RISCV64
