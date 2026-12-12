import Proofs.SHA512Update.ARM64PublicTiming
import Proofs.SHA512Update.ARM64Ambient
import Proofs.BlsFp12Mul.ARMBorrowView

namespace Crypto.Ed25519.Hash.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference (ByteList)
open Crypto.BlsFpSqrt.ARM64.Restricted (restrictMem restricted_read64 restricted_read8 restricted_scope)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write code_view)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.SHA512Final.ARM64 (FramedSchedule)
open Crypto.Reference.SHA512Update (updateByteList)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Update.ARM64
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.SHA512Blocks.ARM64.Caller (OrdinaryABI)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency true in
theorem updateChild {base : Word} {s : Arm64.State} {message : ByteList} {extent : Nat}
    (c : CallerMemory base s message extent)
    (rights : ScopedPermissions (updateScope base s extent) s.mem)
    (fit : (readInput s.mem (s.readReg64 .x0)).count.toNat + message.bytes.size < 2 ^ 64) :
    ∃ out events, LinkedReplay s events out ∧
      events.length ≤ 18000 * message.bytes.size + 18000 ∧ OrdinaryABI s out ∧
      StateMatches out.mem (s.readReg64 .x0) (updateByteList (readInput s.mem (s.readReg64 .x0)) message fit).2 := by
  have pub : PublicEntry s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have run {out events} (path : LinkedReplay s events out)
      (bound : events.length ≤ 18000 * message.bytes.size + 18000)
      (abi : OrdinaryABI s out)
      (value : StateMatches out.mem (s.readReg64 .x0)
        (updateByteList (readInput s.mem (s.readReg64 .x0)) message fit).2) :
      ∃ out events, LinkedReplay s events out ∧ events.length ≤ 18000 * message.bytes.size + 18000 ∧
        OrdinaryABI s out ∧
        StateMatches out.mem (s.readReg64 .x0) (updateByteList (readInput s.mem (s.readReg64 .x0)) message fit).2 :=
    ⟨out, events, path, bound, abi, value⟩
  have len : (messageCount s).toNat = message.bytes.size := c.payload_count
  by_cases empty : fill s = 0#64
  · obtain ⟨_, _, events, path, _, _, _, cost, shape⟩ := fresh_matched c c pub rights rights empty
    have legal := cost.trans (Nat.add_le_add_left (show 1000 ≤ 18000 by decide) (18000 * (messageCount s).toNat))
    rw [show (messageCount s).toNat = message.bytes.size from c.payload_count] at legal
    have native := (congrArg (LinkedReplay s events) shape).mp path
    by_cases short : messageCount s >>> 7 = 0#64
    · have numeric := congrArg BitVec.toNat short
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, len] at numeric
      change message.bytes.size / 128 = 0 at numeric
      have fillZero : (oldCount s).toNat % 128 = 0 := (fill_size s).symm.trans (congrArg BitVec.toNat empty)
      have small : (oldCount s).toNat % 128 + message.bytes.size < 128 := by omega
      obtain ⟨_, abi, data, _, _⟩ := c.short_update small fit
      rw [freshOutput, if_pos short] at native
      exact run native legal abi data
    · obtain ⟨_, abi, data, _, _⟩ := c.fresh_update rights empty short fit
      rw [freshOutput, if_neg short] at native
      exact run native legal abi data
  · by_cases short : (fill s).toNat + (messageCount s).toNat < 128
    · obtain ⟨events, path, _, _, _, cost⟩ := partial_matched c c pub empty short
      have small : (oldCount s).toNat % 128 + message.bytes.size < 128 := by
        rwa [fill_size, len] at short
      have eq : finish (afterRefill s) = shortOutput s := by
        rw [shortOutput, if_neg empty]
        exact congrArg (fun n => finish (refillRouted (described s) n)) (Nat.min_eq_left (by omega))
      obtain ⟨_, abi, data, _, _⟩ := c.short_update small fit
      have enoughBytes : refillCount s ≤ message.bytes.size := (refillCount_fits s).trans_eq c.payload_count
      exact run ((congrArg (LinkedReplay s events) eq).mp path) (by omega) abi data
    · have enough := Nat.le_of_not_gt short
      by_cases aligned : (refillAlignedState s (refillCount s)).readReg64 .x20 &&& 7#64 = 0#64
      · obtain ⟨_, _, events, path, _, _, _, cost, shape⟩ :=
          aligned_matched c c pub rights rights empty enough aligned
        have native := (congrArg (LinkedReplay s events) shape).mp path
        by_cases zero : refillDirectCount s = 0#64
        · obtain ⟨_, abi, data, _, _⟩ := c.aligned_refill_short_update rights empty enough aligned zero fit
          rw [alignedOutput, if_pos zero] at native
          exact run native cost abi data
        · obtain ⟨_, abi, data, _, _⟩ := c.aligned_refill_direct_update rights empty enough aligned zero fit
          rw [alignedOutput, if_neg zero] at native
          exact run native cost abi data
      · obtain ⟨_, _, events, path, _, _, _, cost, shape⟩ :=
          unaligned_matched c c pub rights rights empty enough aligned
        obtain ⟨_, abi, data, _, _⟩ := c.unaligned_refill_update rights empty enough aligned fit
        exact run ((congrArg (LinkedReplay s events) shape).mp path) cost abi data

def quietEnvironment (scope : BorrowScope) : BorrowEnvironment scope (fun _ => True) where
  advance _ s := s
  event _ _ := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  cpu _ _ := rfl
  cells _ _ _ _ _ := rfl
  accesses _ _ _ := ⟨fun _ _ hit => hit, fun _ _ hit => hit, fun _ _ hit => hit, fun _ _ hit => hit⟩

theorem quiet_replay {scope : BorrowScope} {tick s events out}
    (h : FramedSchedule (quietEnvironment scope) tick s events out)
    (live : out.cpu.status = .Running) : LinkedReplay s.cpu events out.cpu := by
  induction h with
  | nil => exact .nil _ live
  | step form before declared fetched _ _ tail ih => exact .step form before declared fetched (ih live)

theorem updateChildPhysical {base : Word} {s : Arm64.State} {message : ByteList} {extent : Nat}
    (c : CallerMemory base s message extent)
    (rights : ScopedPermissions (updateScope base s extent) s.mem)
    (fit : (readInput s.mem (s.readReg64 .x0)).count.toNat + message.bytes.size < 2 ^ 64)
    (actual : Arm64.State) (cpu : CPUProjection s = CPUProjection actual)
    (held : SameCellsOn (updateScope base s extent).protected s.mem
      (restrictMem (updateScope base s extent) actual.mem)) :
    ∃ out events, LinkedReplay actual events out ∧
      events.length ≤ 18000 * message.bytes.size + 18000 ∧ OrdinaryABI actual out ∧
      StateMatches out.mem (s.readReg64 .x0) (updateByteList (readInput s.mem (s.readReg64 .x0)) message fit).2 ∧
      (∀ event ∈ events, CallAccess (updateScope base s extent) (observedAccessEvent event)) ∧
      (∀ p, ¬(updateScope base s extent).exclusive p → out.mem.cells p = actual.mem.cells p) := by
  obtain ⟨serial, events, steps, bound, abi, state⟩ := updateChild c rights fit
  obtain ⟨final, run, _, cells, physicalABI, _⟩ :=
    native_restricted_schedule steps rights (quietEnvironment _) 0 actual cpu held abi
  have copy := readInput_matches_cells s final.mem serial.mem c.contextValid (fun p h => (cells p (.inl h)).symm)
  have native := quiet_replay (run 0#32) physicalABI.live
  have accesses := steps.borrowed_accesses rights
  refine ⟨final, events, native, bound, physicalABI,
    ⟨copy.chain.trans state.chain, copy.count.trans state.count, copy.tail.trans state.tail⟩, accesses, ?_⟩
  intro p outside
  apply native.frame p
  exact fun event seen write => outside ((accesses event seen).2.1 p write)

noncomputable def updateView (base : Word) (s : Arm64.State) (extent : Nat) :=
  s.setMem (restrictMem (updateScope base s extent) s.mem)

theorem updateView_scope (base : Word) (s : Arm64.State) (extent : Nat) :
    updateScope base (updateView base s extent) extent = updateScope base s extent := rfl

theorem restrictedInput (scope : BorrowScope) (mem : Arm64.Memory) (ctx : Word) :
    readInput (restrictMem scope mem) ctx = readInput mem ctx := by
  have read64 : Arm64.Memory.read64 (restrictMem scope mem) (ctx + 64#64) = mem.read64 (ctx + 64#64) :=
    restricted_read64 _ _ _
  simp only [readInput, Crypto.ChaCha20.readBytes, restricted_read8]
  rw [read64]

theorem updateView_input (base : Word) (s : Arm64.State) (extent : Nat) :
    readInput (updateView base s extent).mem (s.readReg64 .x0) = readInput s.mem (s.readReg64 .x0) :=
  restrictedInput _ _ _

set_option maxRecDepth 12000 in
theorem restrictUpdateMemory {base : Word} {s : Arm64.State} {message : ByteList} {extent : Nat}
    (c : CallerMemory base s message extent) : CallerMemory base (updateView base s extent) message extent := by
  refine ⟨c.pc, c.live, c.spAligned, c.stackSpace, c.contextAligned, c.descriptorAligned, c.frameValid, c.contextValid,
    c.descriptorValid, c.extentFits, c.imageValid, c.messageFits, c.layout, ?_,
    c.contextFrame, c.contextDescriptor, c.contextImage, c.frameDescriptor, c.frameImage,
    fun p h => restrict_byte_read (.inr (.inl h)) (c.contextRead p h),
    fun p h => restrict_byte_write (.inl h) (c.contextWrite p h),
    fun p h => restrict_byte_read (.inr (.inr h)) (c.frameRead p h),
    fun p h => restrict_byte_write (.inr h) (c.frameWrite p h),
    fun p h => restrict_byte_read (.inl (.inl h)) (c.descriptorRead p h),
    fun p h => restrict_byte_read (.inl (.inr h)) (c.imageRead p h),
    ?_, ?_, (restricted_read64 _ _ _).trans c.single, fun i => (restricted_read64 _ _ _).trans (c.table i)⟩
  · exact ⟨(restricted_read64 _ _ _).trans c.encoded.size, (restricted_read64 _ _ _).trans c.encoded.offset,
      (restricted_read64 _ _ _).trans c.encoded.count, fun i => (restricted_read8 _ _ _).trans (c.encoded.bytes i)⟩
  · apply code_view c.updateCode
    intro i hi
    have measured : (Crypto.SHA512Update.ARM64.program base).code.length ≤ 2192 := by
      change (Crypto.SHA512Update.ARM64.program 0#64).code.length ≤ 2192
      decide +kernel
    exact .inl (.inr (caller_region_contains_offset (codeRegion base) c.imageValid i (hi.trans_le measured)))
  · apply code_view c.blockCode
    intro i hi
    have measured : (Crypto.SHA512Block.ARM64.blockProgram (base + 544#64)).code.length ≤ 1648 := by
      change (Crypto.SHA512Block.ARM64.blockProgram 0#64).code.length ≤ 1648
      decide +kernel
    refine .inl (.inr ?_)
    change (codeRegion base).Contains (base + 544#64 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 544 = 544#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset (codeRegion base) c.imageValid _ (by change 544 + i < 2192; omega)

theorem updateChildAdmitted {base : Word} {s : Arm64.State} {message : ByteList} {extent : Nat}
    (c : CallerMemory base s message extent)
    (fit : (readInput s.mem (s.readReg64 .x0)).count.toNat + message.bytes.size < 2 ^ 64) :
    ∃ out events, LinkedReplay s events out ∧
      events.length ≤ 18000 * message.bytes.size + 18000 ∧ OrdinaryABI s out ∧
      StateMatches out.mem (s.readReg64 .x0) (updateByteList (readInput s.mem (s.readReg64 .x0)) message fit).2 ∧
      (∀ event ∈ events, CallAccess (updateScope base s extent) (observedAccessEvent event)) ∧
      (∀ p, ¬(updateScope base s extent).exclusive p → out.mem.cells p = s.mem.cells p) := by
  have viewFit : (readInput (updateView base s extent).mem ((updateView base s extent).readReg64 .x0)).count.toNat +
      message.bytes.size < 2 ^ 64 := by
    change (readInput (updateView base s extent).mem (s.readReg64 .x0)).count.toNat + message.bytes.size < 2 ^ 64
    rw [updateView_input]
    exact fit
  have held := restricted_scope (updateScope base s extent) s.mem
  have rights : ScopedPermissions (updateScope base (updateView base s extent) extent)
      (updateView base s extent).mem := ⟨held.read, held.exec, held.write⟩
  obtain ⟨out, events, path, bound, abi, shape, accesses, frame⟩ := updateChildPhysical (restrictUpdateMemory c)
    rights viewFit s rfl (fun _ _ => rfl)
  change StateMatches out.mem (s.readReg64 .x0)
    (updateByteList (readInput (updateView base s extent).mem (s.readReg64 .x0)) message viewFit).2 at shape
  have same := updateView_input base s extent
  have value : (updateByteList (readInput (updateView base s extent).mem (s.readReg64 .x0)) message viewFit).2 =
      (updateByteList (readInput s.mem (s.readReg64 .x0)) message fit).2 := by
    congr
  exact ⟨out, events, path, bound, abi, value ▸ shape, accesses, frame⟩

end Crypto.Ed25519.Hash.ARM64
