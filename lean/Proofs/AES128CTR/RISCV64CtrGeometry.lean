import Proofs.AES128CTR.RISCV64CtrRegions
import Proofs.AES128CTR.RISCV64EncryptGeometry

namespace Crypto.AES128CTR.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU)
open Crypto.Reference (AES128Schedule)
open Crypto.ChaCha20 (atByte atByte_add)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice frame_base_end regionSlice regionSlice_valid
  regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.ARM64.Imported (read8_of_cell caller_outside_delta caller_region_contains_offset)
open EthLib.Cryptography.Aes (roundKey)

structure CtrXorLayout (s : CPU) : Prop where
  available : 608 ≤ (s.reg 2#5).toNat
  keyValid : (ctrKeyRegion s).Valid
  counterValid : (ctrCounterRegion s).Valid
  sourceValid : (ctrSourceRegion s).Valid
  targetValid : (ctrTargetRegion s).Valid

theorem CtrXorRegions.layout {base} {a : CPU} (r : CtrXorRegions base a) : CtrXorLayout a :=
  ⟨r.available, r.keyValid, r.counterValid, r.sourceValid, r.targetValid⟩

structure CtrXorSeparation (base : BitVec 64) (s : CPU) : Prop where
  stackKey : (ctrStackRegion s).Disjoint (ctrKeyRegion s)
  stackCounter : (ctrStackRegion s).Disjoint (ctrCounterRegion s)
  stackSource : (ctrStackRegion s).Disjoint (ctrSourceRegion s)
  stackTarget : (ctrStackRegion s).Disjoint (ctrTargetRegion s)
  sourceTarget : (ctrSourceRegion s).Disjoint (ctrTargetRegion s)
  keyTarget : (ctrKeyRegion s).Disjoint (ctrTargetRegion s)
  literalsValid : (constantRegion base).Valid
  stackLiterals : (ctrStackRegion s).Disjoint (constantRegion base)
  targetLiterals : (ctrTargetRegion s).Disjoint (constantRegion base)
  loaded : CtrLiteralsLoaded base s.mem

def CtrXorSchedule (s : CPU) (schedule : AES128Schedule) : Prop :=
  ∀ (r : Fin 11) (b : Fin 4),
    blockInPlanes (readPlanesAt s (s.reg 10#5 + BitVec.ofNat 64 (64 * r.val))) b =
      roundKey (Nr := 10) schedule r.val (by omega)

private theorem ctr_saved_slice (s : CPU) : regionSlice (ctrStackRegion s) 496 104 = ⟨savedBase s, 104⟩ :=
  stackRegion_slice _ 608 496 104 (by decide)

private theorem ctr_private_work (s : CPU) : stackRegion (ctrXorStack s) 432 = regionSlice (ctrStackRegion s) 0 432 := by
  unfold stackRegion regionSlice
  rw [ctr_floor, BitVec.add_zero]

private theorem ctr_stream_slice (s : CPU) : regionSlice (ctrStackRegion s) 432 64 = planeRegion (ctrXorStack s) :=
  stackRegion_slice _ 608 432 64 (by decide)

private theorem ctr_outside_stack (s current : CPU) (stack : current.reg 2#5 = ctrXorStack s)
    (valid : (ctrStackRegion s).Valid) (p : BitVec 64) (outside : ¬(ctrStackRegion s).Contains p) :
    OutsideCtrBatch current p := by
  constructor <;> rw [stack]
  · have away := caller_outside_delta (regionSlice (ctrStackRegion s) 432 64)
      (regionSlice_valid _ _ _ valid (by change _ ≤ 608; decide)) p
      (fun hit => outside (regionSlice_inside _ _ _ valid (by change _ ≤ 608; decide) _ hit))
    rw [ctr_stream_slice] at away
    exact away
  · rw [← ctr_floor]
    exact Nat.le_trans (by decide : 432 ≤ 608) (caller_outside_delta _ valid p outside)

set_option maxRecDepth 8192 in
private theorem ctr_stage_cells (base : BitVec 64) (s : CPU) (pc : s.pc = ctrXorPC base 0xba)
    (active : s.reg 20#5 ≠ 0#64) (p : BitVec 64) (away : 64 ≤ (p - s.reg 2#5).toNat) :
    (ctrStaged s).mem.cells p = s.mem.cells p := by
  obtain ⟨zero, before, cursor, keeps⟩ := ctr_batch_start_effect base s pc active
  have stage : CtrBatchResult base (ctrBatchStart s) (ctrStaged s) 4 :=
    ctr_stage_batch_effect base (ctrBatchStart s) 4 (by decide) zero cursor
  rw [stage.bytes, before, keeps 2#5 (by decide)]
  exact writeWords_outside _ _ _ _ _ away

attribute [local irreducible] ctrStaged ctrXorStart runCtrIteration ctrBatchStart ctrCipherBatch ctrIterationCopy

set_option maxRecDepth 8192 in
private theorem iteration_access_of_regions (base : BitVec 64) (s current : CPU) (r : CtrXorLayout s)
    (apart : CtrXorSeparation base s) (i : Nat) (shape : CtrBatchAddresses s current i)
    (pc : current.pc = ctrXorPC base 0xba) (aligned : base.toNat % 2 = 0)
    (active : current.reg 20#5 ≠ 0#64)
    (literalFrame : ∀ p, (constantRegion base).Contains p → current.mem.cells p = s.mem.cells p) :
    CtrIterationAccess current := by
  let ready := ctrEncryptEntry (ctrStaged current)
  have valid : (ctrStackRegion s).Valid := stackRegion_valid _ _ r.available
  obtain ⟨sp, data, key⟩ := ctr_cipher_addresses base current pc active
  have stack : ready.reg 2#5 = ctrXorStack s := sp.trans shape.stack
  have buffer : encrypt4Buffer ready = ctrXorStack s := data.trans shape.stack
  have schedule : ready.reg 10#5 = s.reg 10#5 := key.trans shape.key
  have work : encryptStackRegion ready = regionSlice (ctrStackRegion s) 0 432 := by
    unfold encryptStackRegion
    rw [stack, ctr_private_work]
  have stream : encryptDataRegion ready = regionSlice (ctrStackRegion s) 432 64 := by
    unfold encryptDataRegion
    rw [buffer, ctr_stream_slice]
    rfl
  have keys : encryptKeyRegion ready = ctrKeyRegion s := by
    unfold encryptKeyRegion ctrKeyRegion
    rw [schedule]
  obtain ⟨_, atCall⟩ := ctr_stage_regs base current pc active
  have called := ctr_encrypt_entry_effect base (ctrStaged current) atCall
  have memory : ready.mem = (ctrStaged current).mem := by rw [show ready = _ from called]; rfl
  have literalCell (i : Fin 30) : ready.mem.cells (literalAddress base i) = s.mem.cells (literalAddress base i) := by
    let p := literalAddress base i
    have here : (constantRegion base).Contains p :=
      caller_region_contains_offset _ apart.literalsValid _ i.isLt
    have away := ctr_outside_stack s current shape.stack valid p (fun h => apart.stackLiterals p ⟨h, here⟩)
    rw [memory]
    exact (ctr_stage_cells base current pc active p away.buffer).trans (literalFrame p here)
  have layout : Encrypt4Separation base ready := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, apart.literalsValid, ?_, ?_, ?_⟩
    · rw [stack]
      have limit : (ctrXorStack s).toNat + 176 = (s.reg 2#5).toNat :=
        frame_base_end _ _ (by have := r.available; omega)
      have := r.available
      omega
    · rw [stream]; exact regionSlice_valid _ _ _ valid (by change _ ≤ 608; decide)
    · rw [keys]; exact r.keyValid
    · rw [work, stream]; exact regionSlices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 608; decide)
    · rw [work, keys]
      exact disjoint_subsets apart.stackKey (regionSlice_inside _ _ _ valid (by change _ ≤ 608; decide)) (fun _ h => h)
    · rw [keys, stream]
      exact disjoint_subsets (regions_disjoint_swap apart.stackKey) (fun _ h => h)
        (regionSlice_inside _ _ _ valid (by change _ ≤ 608; decide))
    · rw [work]; exact disjoint_subsets apart.stackLiterals
        (regionSlice_inside _ _ _ valid (by change _ ≤ 608; decide)) (fun _ h => h)
    · rw [stream]; exact disjoint_subsets apart.stackLiterals
        (regionSlice_inside _ _ _ valid (by change _ ≤ 608; decide)) (fun _ h => h)
    · refine ⟨fun j => (read8_of_cell _ (literalCell j)).trans (apart.loaded.bytes j), ?_⟩
      intro j
      unfold Arm64.Memory.perm
      rw [literalCell]
      exact apart.loaded.immutable j
  have encrypt := encrypt4_access_of_regions base ready (congrArg CPU.pc (ctr_encrypt_entry_effect base _ atCall))
    aligned layout
  obtain ⟨src, dst, staged, size⟩ := ctr_copy_addresses base current pc aligned active encrypt
  have count := shape.count
  refine ⟨active, encrypt, ?_⟩
  constructor
  · intro j inSrc k inDst same
    rw [size] at inSrc inDst
    rw [src, dst, shape.source, shape.target, atByte_add, atByte_add] at same
    have srcMember := caller_region_contains_offset _ r.sourceValid (64 * i + j) (by
      change _ < (s.reg 14#5).toNat; omega)
    have dstMember : (ctrTargetRegion s).Contains (atByte (s.reg 13#5) (64 * i + k)) :=
      caller_region_contains_offset _ r.targetValid (64 * i + k) (by change _ < (s.reg 14#5).toNat; omega)
    exact apart.sourceTarget (atByte (s.reg 12#5) (64 * i + j)) ⟨srcMember, same.symm ▸ dstMember⟩
  · intro j inStream k inDst same
    rw [size] at inStream inDst
    rw [staged, shape.stack, stage_address, dst, shape.target, atByte_add] at same
    have cap : ctrChunkSize current ≤ 64 := Nat.min_le_left _ _
    have stackMember := caller_region_contains_offset _ valid (432 + j) (by change _ < 608; omega)
    have dstMember : (ctrTargetRegion s).Contains (atByte (s.reg 13#5) (64 * i + k)) :=
      caller_region_contains_offset _ r.targetValid (64 * i + k) (by change _ < (s.reg 14#5).toNat; omega)
    exact apart.stackTarget _ ⟨stackMember, same.symm ▸ dstMember⟩

private theorem ctr_batch_shape (base : BitVec 64) (s start : CPU) (i : Nat)
    (opened : CtrXorEntryResult base s start)
    (progress : CtrBatchProgress base start (runCtrBatches start i) i)
    (active : i < ctrBatches start) :
    CtrBatchAddresses s (runCtrBatches start i) i ∧
      (runCtrBatches start i).reg 20#5 ≠ 0#64 := by
  have count : ctrRemaining start = (s.reg 14#5).toNat := congrArg BitVec.toNat opened.count
  have enough : 64 * i < ctrRemaining start := by unfold ctrBatches at active; omega
  have done : ctrCompleted start i = 64 * i := Nat.min_eq_right enough.le
  refine ⟨⟨progress.stack.trans opened.stack, progress.schedule.trans opened.schedule, ?_, ?_, ?_⟩, ?_⟩
  · rw [progress.source, show copySource start = _ from opened.source, done]
  · rw [progress.target, show copyTarget start = _ from opened.target, done]
  · change 64 * i + min 64 (ctrRemaining (runCtrBatches start i)) ≤ _
    rw [progress.count, ← count]
    omega
  · intro empty
    have h : ctrRemaining (runCtrBatches start i) = 0 := congrArg BitVec.toNat empty
    rw [progress.count] at h
    omega

private theorem ctr_key_byte (s : CPU) (r : CtrXorLayout s) (round : Fin 11) (lane byte : Fin 8) :
    (ctrKeyRegion s).Contains
      (mixLaneAddress (s.reg 10#5 + BitVec.ofNat 64 (64 * round.val)) lane + BitVec.ofNat 64 byte.val) := by
  have fit : 64 * round.val + 8 * lane.val + byte.val < (ctrKeyRegion s).bytes := by
    have := round.isLt
    have := lane.isLt
    have := byte.isLt
    change _ < 704
    omega
  simpa only [ctrKeyRegion, mixLaneAddress, BitVec.ofNat_add, BitVec.add_assoc] using
    caller_region_contains_offset (ctrKeyRegion s) r.keyValid _ fit


private def KeyFrame (base : BitVec 64) (s current : CPU) : Prop :=
  ∀ p, (ctrKeyRegion s).Contains p ∨ (constantRegion base).Contains p → current.mem.cells p = s.mem.cells p

set_option maxRecDepth 8192 in
private theorem ctr_iteration_keys_frame (base : BitVec 64) (s current : CPU) (schedule : AES128Schedule)
    (r : CtrXorLayout s) (apart : CtrXorSeparation base s) (encoded : CtrXorSchedule s schedule)
    (n : Nat) (shape : CtrBatchAddresses s current n) (pc : current.pc = ctrXorPC base 0xba)
    (aligned : base.toNat % 2 = 0) (active : current.reg 20#5 ≠ 0#64) (frame : KeyFrame base s current) :
    CtrIterationAccess current ∧ CtrIterationKeys current schedule ∧ KeyFrame base s (runCtrIteration current) := by
  have valid : (ctrStackRegion s).Valid := stackRegion_valid _ _ r.available
  have access := iteration_access_of_regions base s current r apart n shape pc aligned active (fun p h => frame p (.inr h))
  have effect : CtrIterationEffect base current (ctrStaged current) (ctrCipherBatch current) (runCtrIteration current) :=
    ctr_iteration_effect base current pc aligned access
  have safe (p : BitVec 64) (here : (ctrKeyRegion s).Contains p ∨ (constantRegion base).Contains p) :
      OutsideCtrBatch current p :=
    ctr_outside_stack s current shape.stack valid p (fun off =>
      here.elim (fun h => apart.stackKey p ⟨off, h⟩) (fun h => apart.stackLiterals p ⟨off, h⟩))
  have keys : CtrIterationKeys current schedule := by
    intro round block
    rw [shape.key]
    have reads : readPlanesAt (ctrStaged current) (s.reg 10#5 + BitVec.ofNat 64 (64 * round.val)) =
        readPlanesAt s (s.reg 10#5 + BitVec.ofNat 64 (64 * round.val)) := by
      funext lane
      apply read64_eq_of_cells
      intro byte
      have member := ctr_key_byte s r round lane byte
      have away := (safe _ (.inl member)).buffer
      exact (ctr_stage_cells base current pc active _ away).trans (frame _ (.inl member))
    rw [reads]
    exact encoded round block
  refine ⟨access, keys, ?_⟩
  intro p here
  have off := safe p here
  have targetAway : ctrChunkSize current ≤ (p - copyTarget current).toNat := by
    rw [shape.target]
    apply caller_outside_delta (regionSlice (ctrTargetRegion s) (64 * n) (ctrChunkSize current))
      (regionSlice_valid _ _ _ r.targetValid shape.count)
    intro hit
    have inside := regionSlice_inside _ _ _ r.targetValid shape.count p hit
    exact here.elim (fun h => apart.keyTarget p ⟨h, inside⟩) (fun h => apart.targetLiterals p ⟨inside, h⟩)
  exact (effect.writes.2 p targetAway).trans ((effect.cipherFrame p off.buffer off.work).trans (frame p here))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1300000 in
private theorem ctr_batches_access_of_regions (base : BitVec 64) (s start : CPU) (schedule : AES128Schedule)
    (aligned : base.toNat % 2 = 0) (r : CtrXorLayout s) (apart : CtrXorSeparation base s)
    (encoded : CtrXorSchedule s schedule) (opened : CtrXorEntryResult base s start)
    (outsideSaved : ∀ p, ¬(ctrStackRegion s).Contains p → 104 ≤ (p - savedBase s).toNat) :
    CtrBatchesAccess start schedule (ctrBatches start) := by
  have prefixes (n : Nat) (bound : n ≤ ctrBatches start) :
      (∀ i < n, CtrIterationAccess (runCtrBatches start i) ∧ CtrIterationKeys (runCtrBatches start i) schedule) ∧ KeyFrame base s (runCtrBatches start n) := by
    induction n with
    | zero =>
      refine ⟨fun _ fit => by omega, ?_⟩
      intro p here
      change start.mem.cells p = s.mem.cells p
      rw [opened.memory]
      exact writeWords_outside _ _ _ _ _ (outsideSaved p (fun h =>
        here.elim (fun key => apart.stackKey p ⟨h, key⟩) (fun literal => apart.stackLiterals p ⟨h, literal⟩)))
    | succ n ih =>
      obtain ⟨earlier, frame⟩ := ih (by omega)
      let current := runCtrBatches start n
      have progress := ctr_batches_effect base start n opened.pc aligned (fun i fit => (earlier i fit).1)
      obtain ⟨shape, active⟩ := ctr_batch_shape base s start n opened progress (by omega)
      obtain ⟨access, keys, after⟩ :=
        ctr_iteration_keys_frame base s current schedule r apart encoded n shape progress.pc aligned active frame
      refine ⟨?_, ?_⟩
      · intro i fit
        by_cases old : i < n
        · exact earlier i old
        · have same : i = n := by omega
          subst i
          exact ⟨access, keys⟩
      · change KeyFrame base s (runCtrIteration current)
        exact after
  have batches := (prefixes (ctrBatches start) (Nat.le_refl _)).1
  exact ⟨fun i fit => (batches i fit).1, fun i fit => (batches i fit).2⟩


set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
theorem ctr_xor_separation_of_regions (base : BitVec 64) (s : CPU) (schedule : AES128Schedule)
    (pc : s.pc = ctrXorPC base 0) (aligned : base.toNat % 2 = 0) (r : CtrXorLayout s)
    (apart : CtrXorSeparation base s) (encoded : CtrXorSchedule s schedule) :
    CtrXorLeafAccess s schedule := by
  let start := ctrXorStart s
  let saved := regionSlice (ctrStackRegion s) 496 104
  have valid : (ctrStackRegion s).Valid := stackRegion_valid _ _ r.available
  have savedValid : saved.Valid := regionSlice_valid _ _ _ valid (by change _ ≤ 608; decide)
  have insideSaved : ∀ p, saved.Contains p → (ctrStackRegion s).Contains p :=
    regionSlice_inside _ _ _ valid (by change _ ≤ 608; decide)
  have outsideSaved (p : BitVec 64) (away : ¬ (ctrStackRegion s).Contains p) : 104 ≤ (p - savedBase s).toNat := by
    have limit := caller_outside_delta saved savedValid p (fun h => away (insideSaved p h))
    dsimp only [saved] at limit
    rw [ctr_saved_slice] at limit
    exact limit
  have counter : CtrCounterRead s := by
    intro i
    have here := caller_region_contains_offset (ctrCounterRegion s) r.counterValid i.val i.isLt
    exact outsideSaved _ (fun h => apart.stackCounter _ ⟨h, here⟩)
  have opened := ctr_xor_entry_effect base s pc counter
  have count : ctrRemaining start = (s.reg 14#5).toNat := congrArg BitVec.toNat opened.count
  have payload : CtrPayloadSeparation start := by
    constructor
    · intro i fit
      rw [count] at fit
      rw [show copySource start = _ from opened.source]
      exact ctr_outside_stack s start opened.stack valid _
        (fun h => apart.stackSource _ ⟨h, caller_region_contains_offset _ r.sourceValid i fit⟩)
    · intro i fit
      rw [count] at fit
      rw [show copyTarget start = _ from opened.target]
      exact ctr_outside_stack s start opened.stack valid _
        (fun h => apart.stackTarget _ ⟨h, caller_region_contains_offset _ r.targetValid i fit⟩)
    · intro i fit
      rw [count] at fit ⊢
      rw [show copyTarget start = _ from opened.target, show copySource start = _ from opened.source]
      exact region_byte_outside r.sourceValid r.targetValid apart.sourceTarget i fit
  have batches := ctr_batches_access_of_regions base s start schedule aligned r apart encoded opened outsideSaved
  refine ⟨counter, payload, batches, ?_, ?_⟩
  · intro i fit
    exact outsideSaved _ (fun h => apart.stackSource _ ⟨h, caller_region_contains_offset _ r.sourceValid i fit⟩)
  · intro i j
    have fit : 8 * i.val + j.val < saved.bytes := by have := i.isLt; have := j.isLt; change _ < 104; omega
    have away := region_byte_outside savedValid r.targetValid
      (disjoint_subsets apart.stackTarget insideSaved (fun _ h => h)) _ fit
    dsimp only [saved] at away
    rw [ctr_saved_slice, BitVec.ofNat_add, ← BitVec.add_assoc] at away
    exact away

end Crypto.AES128CTR.RISCV64
