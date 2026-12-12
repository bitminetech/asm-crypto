import Proofs.SHA512Update.ARM64PublicTiming
import Proofs.SHA512Update.ARM64Ambient
import Proofs.BlsFp12Mul.ARMBorrowView

namespace Crypto.Ed25519.Hash.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference (ByteList)
open Crypto.BlsFpSqrt.ARM64.Restricted (restrictMem restricted_read64 restricted_read8 restricted_scope)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write code_view)
open Crypto.ARM64.Imported (caller_region_contains_offset InstructionObservation)
open Crypto.SHA512Final.ARM64 (FramedSchedule)
open Crypto.Reference.SHA512Update (updateByteList)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Update.ARM64
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.SHA512Blocks.ARM64.Caller (OrdinaryABI updateReturned)

def updateOutput (s : Arm64.State) (size : Nat) : Arm64.State :=
  if fill s = 0#64 then freshOutput s size
  else if (fill s).toNat + (messageCount s).toNat < 128 then shortOutput s
  else if (refillAlignedState s (refillCount s)).readReg64 .x20 &&& 7#64 = 0#64 then alignedOutput s size
  else updateReturned (slowTail s ((size - refillCount s) / 128)) ((size - refillCount s) % 128)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency true in
theorem updateOutput_value {base : Word} {s : Arm64.State} {message : ByteList} {extent : Nat}
    (c : CallerMemory base s message extent)
    (rights : ScopedPermissions (updateScope base s extent) s.mem)
    (fit : (readInput s.mem (s.readReg64 .x0)).count.toNat + message.bytes.size < 2 ^ 64) :
    StateMatches (updateOutput s message.bytes.size).mem (s.readReg64 .x0)
      (updateByteList (readInput s.mem (s.readReg64 .x0)) message fit).2 := by
  have len : (messageCount s).toNat = message.bytes.size := c.payload_count
  unfold updateOutput
  split
  next empty =>
    by_cases short : messageCount s >>> 7 = 0#64
    · have numeric := congrArg BitVec.toNat short
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, len] at numeric
      change message.bytes.size / 128 = 0 at numeric
      have fillZero : (oldCount s).toNat % 128 = 0 := (fill_size s).symm.trans (congrArg BitVec.toNat empty)
      have small : (oldCount s).toNat % 128 + message.bytes.size < 128 := by omega
      rw [freshOutput, if_pos short]
      exact (c.short_update small fit).2.2.1
    · rw [freshOutput, if_neg short]
      exact (c.fresh_update rights empty short fit).2.2.1
  next empty =>
    split
    next short =>
      have small : (oldCount s).toNat % 128 + message.bytes.size < 128 := by rwa [fill_size, len] at short
      exact (c.short_update small fit).2.2.1
    next short =>
      have enough := Nat.le_of_not_gt short
      split
      next aligned =>
        by_cases zero : refillDirectCount s = 0#64
        · rw [alignedOutput, if_pos zero]
          exact (c.aligned_refill_short_update rights empty enough aligned zero fit).2.2.1
        · rw [alignedOutput, if_neg zero]
          exact (c.aligned_refill_direct_update rights empty enough aligned zero fit).2.2.1
      next unaligned =>
        exact (c.unaligned_refill_update rights empty enough unaligned fit).2.2.1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency true in
theorem updateChildMatched {base : Word} {s t : Arm64.State} {m n : ByteList} {ex ey : Nat}
    (a : CallerMemory base s m ex) (b : CallerMemory base t n ey) (pub : PublicEntry s t)
    (rightsS : ScopedPermissions (updateScope base s ex) s.mem)
    (rightsT : ScopedPermissions (updateScope base t ey) t.mem) :
    ∃ events, LinkedReplay s events (updateOutput s m.bytes.size) ∧
      LinkedReplay t events (updateOutput t n.bytes.size) ∧
      events.length ≤ 18000 * m.bytes.size + 18000 ∧
      OrdinaryABI s (updateOutput s m.bytes.size) ∧ OrdinaryABI t (updateOutput t n.bytes.size) := by
  unfold updateOutput
  by_cases empty : fill s = 0#64
  · have emptyT : fill t = 0#64 := pub.filled.symm.trans empty
    obtain ⟨_, _, ev, x, y, abiX, abiY, cost, rfl, rfl⟩ := fresh_matched_both a b pub rightsS rightsT empty
    rw [if_pos empty, if_pos emptyT]
    exact ⟨ev, x, y, by rw [a.payload_count] at cost; omega, abiX, abiY⟩
  have emptyT : fill t ≠ 0#64 := by rwa [← pub.filled]
  rw [if_neg empty, if_neg emptyT]
  by_cases short : (fill s).toNat + (messageCount s).toNat < 128
  · have shortT : (fill t).toNat + (messageCount t).toNat < 128 := by rwa [← pub.filled, ← pub.length]
    obtain ⟨ev, x, y, abiX, abiY, cost⟩ := partial_matched a b pub empty short
    have shape {u : Arm64.State} (active : fill u ≠ 0#64)
        (small : (fill u).toNat + (messageCount u).toNat < 128) : finish (afterRefill u) = shortOutput u := by
      rw [shortOutput, if_neg active]
      exact congrArg (fun k => finish (refillRouted (described u) k)) (Nat.min_eq_left (by omega))
    rw [shape empty short] at x abiX
    rw [shape emptyT shortT] at y abiY
    rw [if_pos short, if_pos shortT]
    have enoughBytes : refillCount s ≤ m.bytes.size := (refillCount_fits s).trans_eq a.payload_count
    exact ⟨ev, x, y, by omega, abiX, abiY⟩
  have shortT : ¬ (fill t).toNat + (messageCount t).toNat < 128 := by rwa [← pub.filled, ← pub.length]
  rw [if_neg short, if_neg shortT]
  have complete := Nat.le_of_not_gt short
  obtain ⟨_, _, _, same, _⟩ := refill_resume_matched a b pub empty complete
  rw [← same.source]
  split
  next aligned =>
    obtain ⟨_, _, ev, x, y, abiX, abiY, cost, rfl, rfl⟩ :=
      aligned_matched_both a b pub rightsS rightsT empty complete aligned
    exact ⟨ev, x, y, cost, abiX, abiY⟩
  next unaligned =>
    obtain ⟨_, _, ev, x, y, abiX, abiY, cost, rfl, rfl⟩ :=
      unaligned_matched_both a b pub rightsS rightsT empty complete unaligned
    exact ⟨ev, x, y, cost, abiX, abiY⟩

theorem updateChild {base : Word} {s : Arm64.State} {message : ByteList} {extent : Nat}
    (c : CallerMemory base s message extent)
    (rights : ScopedPermissions (updateScope base s extent) s.mem)
    (fit : (readInput s.mem (s.readReg64 .x0)).count.toNat + message.bytes.size < 2 ^ 64) :
    ∃ out events, LinkedReplay s events out ∧
      events.length ≤ 18000 * message.bytes.size + 18000 ∧ OrdinaryABI s out ∧
      StateMatches out.mem (s.readReg64 .x0) (updateByteList (readInput s.mem (s.readReg64 .x0)) message fit).2 := by
  have pub : PublicEntry s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨events, path, _, cost, abi, _⟩ := updateChildMatched c c pub rights rights
  exact ⟨_, events, path, cost, abi, updateOutput_value c rights fit⟩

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

theorem transferUpdateChild {base : Word} {s : Arm64.State} {message : ByteList} {extent : Nat}
    (c : CallerMemory base s message extent)
    (rights : ScopedPermissions (updateScope base s extent) s.mem)
    (fit : (readInput s.mem (s.readReg64 .x0)).count.toNat + message.bytes.size < 2 ^ 64)
    {events} (steps : LinkedReplay s events (updateOutput s message.bytes.size))
    (abi : OrdinaryABI s (updateOutput s message.bytes.size))
    (actual : Arm64.State) (cpu : CPUProjection s = CPUProjection actual)
    (held : SameCellsOn (updateScope base s extent).protected s.mem
      (restrictMem (updateScope base s extent) actual.mem)) :
    ∃ out, LinkedReplay actual events out ∧ OrdinaryABI actual out ∧
      StateMatches out.mem (s.readReg64 .x0) (updateByteList (readInput s.mem (s.readReg64 .x0)) message fit).2 ∧
      (∀ event ∈ events, CallAccess (updateScope base s extent) (observedAccessEvent event)) ∧
      (∀ p, ¬(updateScope base s extent).exclusive p → out.mem.cells p = actual.mem.cells p) := by
  have state := updateOutput_value c rights fit
  obtain ⟨final, run, _, cells, physicalABI, _⟩ :=
    native_restricted_schedule steps rights (quietEnvironment _) 0 actual cpu held abi
  have copy := readInput_matches_cells s final.mem (updateOutput s message.bytes.size).mem c.contextValid (fun p h => (cells p (.inl h)).symm)
  have native := quiet_replay (run 0#32) physicalABI.live
  have accesses := steps.borrowed_accesses rights
  refine ⟨final, native, physicalABI,
    ⟨copy.chain.trans state.chain, copy.count.trans state.count, copy.tail.trans state.tail⟩, accesses, ?_⟩
  intro p outside
  apply native.frame p
  exact fun event seen write => outside ((accesses event seen).2.1 p write)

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
  have pub : PublicEntry s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨events, steps, _, bound, abi, _⟩ := updateChildMatched c c pub rights rights
  obtain ⟨out, path, physicalABI, value, access, unchanged⟩ :=
    transferUpdateChild c rights fit steps abi actual cpu held
  exact ⟨out, events, path, bound, physicalABI, value, access, unchanged⟩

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

private theorem updateView_fit {base : Word} {s : Arm64.State} {message : ByteList} {extent : Nat}
    (fit : (readInput s.mem (s.readReg64 .x0)).count.toNat + message.bytes.size < 2 ^ 64) :
    (readInput (updateView base s extent).mem ((updateView base s extent).readReg64 .x0)).count.toNat +
      message.bytes.size < 2 ^ 64 := by
  change (readInput (updateView base s extent).mem (s.readReg64 .x0)).count.toNat + message.bytes.size < 2 ^ 64
  rw [updateView_input]
  exact fit

private theorem updateView_rights {base : Word} {s : Arm64.State} {extent : Nat} :
    ScopedPermissions (updateScope base (updateView base s extent) extent) (updateView base s extent).mem := by
  have held := restricted_scope (updateScope base s extent) s.mem
  exact ⟨held.read, held.exec, held.write⟩

private theorem updateView_public {base : Word} {s t : Arm64.State} {ex ey : Nat} (pub : PublicEntry s t) :
    PublicEntry (updateView base s ex) (updateView base t ey) := by
  constructor
  · exact pub.stack
  · exact pub.context
  · exact pub.descriptor
  · simpa only [messageStart, updateView, Arm64.State.setMem, restricted_read64] using pub.source
  · simpa only [messageCount, updateView, Arm64.State.setMem, restricted_read64] using pub.length
  · simpa only [fill, oldCount, updateView, Arm64.State.setMem, restricted_read64] using pub.filled
  · exact pub.link

structure PhysicalUpdate {base : Word} (s : Arm64.State) (message : ByteList) (extent : Nat)
    (fit : (readInput s.mem (s.readReg64 .x0)).count.toNat + message.bytes.size < 2 ^ 64)
    (events : List InstructionObservation) (out : Arm64.State) : Prop where
  path : LinkedReplay s events out
  abi : OrdinaryABI s out
  value : StateMatches out.mem (s.readReg64 .x0)
    (updateByteList (readInput s.mem (s.readReg64 .x0)) message fit).2
  access : ∀ event ∈ events, CallAccess (updateScope base s extent) (observedAccessEvent event)
  outside : ∀ p, ¬(updateScope base s extent).exclusive p → out.mem.cells p = s.mem.cells p

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 12000 in
private theorem transferUpdateAdmitted {base : Word} {s : Arm64.State} {message : ByteList} {extent : Nat}
    (c : CallerMemory base s message extent)
    (fit : (readInput s.mem (s.readReg64 .x0)).count.toNat + message.bytes.size < 2 ^ 64)
    {events}
    (path : LinkedReplay (updateView base s extent) events
      (updateOutput (updateView base s extent) message.bytes.size))
    (abi : OrdinaryABI (updateView base s extent) (updateOutput (updateView base s extent) message.bytes.size)) :
    ∃ out, PhysicalUpdate (base := base) s message extent fit events out := by
  obtain ⟨out, physical, abi, shape, access, outside⟩ := transferUpdateChild (restrictUpdateMemory c)
    updateView_rights (updateView_fit (base := base) (extent := extent) fit) path abi s rfl (fun _ _ => rfl)
  change StateMatches out.mem (s.readReg64 .x0)
    (updateByteList (readInput (updateView base s extent).mem (s.readReg64 .x0))
      message (updateView_fit (base := base) (extent := extent) fit)).2 at shape
  have value : (updateByteList (readInput (updateView base s extent).mem (s.readReg64 .x0))
      message (updateView_fit (base := base) (extent := extent) fit)).2 =
      (updateByteList (readInput s.mem (s.readReg64 .x0)) message fit).2 := by
    have same := updateView_input base s extent
    congr
  exact ⟨out, physical, abi, value ▸ shape, access, outside⟩

theorem updateChildAdmittedMatched {base : Word} {s t : Arm64.State} {m n : ByteList} {ex ey : Nat}
    (a : CallerMemory base s m ex) (b : CallerMemory base t n ey) (pub : PublicEntry s t)
    (fitS : (readInput s.mem (s.readReg64 .x0)).count.toNat + m.bytes.size < 2 ^ 64)
    (fitT : (readInput t.mem (t.readReg64 .x0)).count.toNat + n.bytes.size < 2 ^ 64) :
    ∃ outS outT events, PhysicalUpdate (base := base) s m ex fitS events outS ∧
      PhysicalUpdate (base := base) t n ey fitT events outT ∧ events.length ≤ 18000 * m.bytes.size + 18000 := by
  obtain ⟨events, ps, pt, cost, as', at'⟩ := updateChildMatched (restrictUpdateMemory a) (restrictUpdateMemory b)
    (updateView_public pub) updateView_rights updateView_rights
  obtain ⟨outS, rs⟩ := transferUpdateAdmitted a fitS ps as'
  obtain ⟨outT, rt⟩ := transferUpdateAdmitted b fitT pt at'
  exact ⟨outS, outT, events, rs, rt, cost⟩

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
