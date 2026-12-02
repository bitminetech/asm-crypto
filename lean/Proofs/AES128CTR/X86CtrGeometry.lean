import Proofs.AES128CTR.X86CtrFrameRegions
import Proofs.AES128CTR.X86EncryptGeometry

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Region)
open Crypto.Reference (AES128Schedule CTRIncrement)
open Crypto.ChaCha20 (atByte atByte_add)
open Crypto.X86_64 (byteView byteView_read)
open Crypto.HMACSHA256.X86_64 (savedBase store64_outside)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open EthLib.Cryptography.Aes (roundKey)

structure CtrXorLayout (base : Val) (s : Cpu) : Prop where
  stackValid : (ctrStackAllocation s).Valid
  counterValid : (ctrCounterRegion s).Valid
  keyValid : (ctrScheduleRegion s).Valid
  sourceValid : (ctrSourceRegion s).Valid
  targetValid : (ctrTargetRegion s).Valid
  literalsValid : (literalRegion base).Valid
  stackKey : (ctrStackAllocation s).Disjoint (ctrScheduleRegion s)
  stackCounter : (ctrStackAllocation s).Disjoint (ctrCounterRegion s)
  stackSource : (ctrStackAllocation s).Disjoint (ctrSourceRegion s)
  stackTarget : (ctrStackAllocation s).Disjoint (ctrTargetRegion s)
  stackLiterals : (ctrStackAllocation s).Disjoint (literalRegion base)
  sourceTarget : (ctrSourceRegion s).Disjoint (ctrTargetRegion s)
  keyTarget : (ctrScheduleRegion s).Disjoint (ctrTargetRegion s)
  literalsTarget : (literalRegion base).Disjoint (ctrTargetRegion s)

def CtrXorSchedule (s : Cpu) (schedule : AES128Schedule) : Prop :=
  ∀ (r : Fin 11) (b : Fin 4),
    blockInPlanes (encryptReadPlanes s (s.regs.get .rdi + BitVec.ofNat 64 (64 * r.val))) b =
      roundKey (Nr := 10) schedule r.val (by omega)

private theorem saved_slice (s : Cpu) : regionSlice (ctrStackAllocation s) 496 56 = ⟨savedBase s, 56⟩ := by
  change (⟨s.regs.get .rsp - 48#64 - 72#64 - 424#64 + 496#64, 56⟩ : Region) = ⟨s.regs.get .rsp - 48#64, 56⟩
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem frame_slice (s : Cpu) : regionSlice (ctrStackAllocation s) 424 120 = ⟨ctrXorStack s, 120⟩ := by
  change (⟨ctrXorStack s - 424#64 + 424#64, 120⟩ : Region) = _
  rw [BitVec.sub_add_cancel]

private theorem mode_slice (s : Cpu) : regionSlice (ctrStackAllocation s) 488 8 = ⟨ctrXorStack s + 64#64, 8⟩ := by
  change (⟨ctrXorStack s - 424#64 + 488#64, 8⟩ : Region) = _
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem cipher_stack (s call : Cpu)
    (stack : call.regs.get .rsp = ctrXorStack s - 8#64) :
    encryptStackRegion call = regionSlice (ctrStackAllocation s) 0 424 := by
  unfold encryptStackRegion encrypt4WorkTop Crypto.Poly1305.X86_64.callerStack
  rw [stack]
  change (⟨ctrXorStack s - 8#64 - 48#64 - 8#64 - 360#64, 424⟩ : Region) =
    ⟨ctrXorStack s - 424#64 + 0#64, 424⟩
  rw [BitVec.add_zero]
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem stream_slice (s : Cpu) : regionSlice (ctrStackAllocation s) 424 64 = planeRegion (ctrXorStack s) := by
  change (⟨ctrXorStack s - 424#64 + 424#64, 64⟩ : Region) = _
  rw [BitVec.sub_add_cancel]
  rfl

private theorem call_link_slice (s : Cpu) :
    regionSlice (ctrStackAllocation s) 416 8 = ⟨ctrXorStack s - 8#64, 8⟩ := by
  change (⟨ctrXorStack s - 424#64 + 416#64, 8⟩ : Region) = _
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem loop_outside {base : Val} {s current : Cpu} (r : CtrXorLayout base s)
    (sp : current.regs.get .rsp = ctrXorStack s) (p : Val) (off : ¬(ctrStackAllocation s).Contains p) :
    OutsideCtrBatch current p := by
  constructor <;> rw [sp]
  · have stream := caller_outside_delta (regionSlice (ctrStackAllocation s) 424 64)
      (regionSlice_valid _ _ _ r.stackValid (by change _ ≤ 552; decide)) p
      (fun h => off (regionSlice_inside _ _ _ r.stackValid (by change _ ≤ 552; decide) p h))
    rw [stream_slice] at stream
    exact stream
  · exact Nat.le_trans (by decide : 424 ≤ 552) (caller_outside_delta _ r.stackValid p off)

private theorem ctr_key_slot (s : Cpu) {base : Val} (r : CtrXorLayout base s) (i : Fin 11) :
    let slot := planeRegion (s.regs.get .rdi + BitVec.ofNat 64 (64 * i.val))
    slot.Valid ∧ ∀ p, slot.Contains p → (ctrScheduleRegion s).Contains p := by
  have fit : 64 * i.val + 64 ≤ (ctrScheduleRegion s).bytes := by have := i.isLt; change _ ≤ 704; omega
  exact ⟨regionSlice_valid _ _ _ r.keyValid fit, regionSlice_inside _ _ _ r.keyValid fit⟩

private theorem ctr_key_in (s : Cpu) {base : Val} (r : CtrXorLayout base s) (i : Fin 11) (j k : Fin 8) :
    (ctrScheduleRegion s).Contains
      (laneAddress (s.regs.get .rdi + BitVec.ofNat 64 (64 * i.val)) j + BitVec.ofNat 64 k.val) := by
  obtain ⟨valid, inside⟩ := ctr_key_slot s r i
  exact inside _ (plane_region_byte _ valid j k)

attribute [local irreducible] ctrStaged ctrEncryptEntry

set_option maxRecDepth 8192 in
theorem ctr_encrypt_access_of_regions (base : Val) (s staged : Cpu) (r : CtrXorLayout base s)
    (sp : staged.regs.get .rsp = ctrXorStack s) (key : staged.regs.get .rbx = s.regs.get .rdi)
    (pc : staged.rip = ctrXorPC base 0x77) (live : staged.ms = none)
    (image : canonicalSpan base (literalsOffset + literals.size)) (loaded : CtrLiteralsLoaded base staged.mem) :
    CtrEncryptCallAccess base staged := by
  let call := ctrEncryptEntry staged
  let link := regionSlice (ctrStackAllocation s) 416 8
  have target : canonical (encryptPC base 0) = true := image _ (by decide)
  have shape : call = _ := ctr_encrypt_entry_effect base staged live pc target
  have callSP : call.regs.get .rsp = ctrXorStack s - 8#64 := by rw [shape, Regs.get_set_same, sp]
  have callData : encrypt4Buffer call = ctrXorStack s := by
    unfold encrypt4Buffer
    rw [shape]
    simpa (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same] using sp
  have callKey : call.regs.get .rdi = s.regs.get .rdi := by
    rw [shape]
    simpa (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same] using key
  have work := cipher_stack s call callSP
  have stream : encryptBufferRegion call = regionSlice (ctrStackAllocation s) 424 64 := by
    rw [stream_slice, encryptBufferRegion, callData]
    rfl
  have keys : encryptScheduleRegion call = ctrScheduleRegion s := by unfold encryptScheduleRegion ctrScheduleRegion; rw [callKey]
  have workInside := regionSlice_inside _ 0 424 r.stackValid (by change _ ≤ 552; decide)
  have streamInside := regionSlice_inside _ 424 64 r.stackValid (by change _ ≤ 552; decide)
  have layout : Encrypt4Layout base call := by
    refine ⟨?_, ?_, ?_, r.literalsValid, ?_, ?_, ?_, ?_, ?_⟩
    · rw [work]; exact regionSlice_valid _ _ _ r.stackValid (by change _ ≤ 552; decide)
    · rw [stream]; exact regionSlice_valid _ _ _ r.stackValid (by change _ ≤ 552; decide)
    · rw [keys]; exact r.keyValid
    · rw [work, stream]; exact regionSlices_disjoint _ _ _ _ _ r.stackValid (by decide) (by change _ ≤ 552; decide)
    · rw [work, keys]; exact disjoint_subsets r.stackKey workInside (fun _ h => h)
    · rw [work]; exact disjoint_subsets r.stackLiterals workInside (fun _ h => h)
    · rw [keys, stream]; exact disjoint_subsets (regions_disjoint_swap r.stackKey) (fun _ h => h) streamInside
    · rw [stream]; exact disjoint_subsets (regions_disjoint_swap r.stackLiterals) (fun _ h => h) streamInside
  have linkValid : link.Valid := regionSlice_valid _ _ _ r.stackValid (by change _ ≤ 552; decide)
  have linkIn := regionSlice_inside _ 416 8 r.stackValid (by change _ ≤ 552; decide)
  have linkBase : link.base = ctrXorStack s - 8#64 := congrArg Region.base (call_link_slice s)
  have literalValues : CtrLiteralsLoaded base call.mem := by
    intro i
    have here := caller_region_contains_offset _ r.literalsValid i.val i.isLt
    have away := caller_outside_delta link linkValid _ (fun h => r.stackLiterals _ ⟨linkIn _ h, here⟩)
    rw [linkBase, ← sp] at away
    rw [show call.mem = _ from congrArg Cpu.mem shape, store64_outside _ _ _ _ away, loaded i]
  have leaf := encrypt4_access_of_regions base call ((congrArg Cpu.ms shape).trans live)
    (congrArg Cpu.rip shape) layout image literalValues
  refine ⟨target, image _ (by decide), leaf, ?_, ?_⟩
  · intro i j
    have valid : (planeRegion (ctrXorStack s)).Valid := by
      rw [← stream_slice]; exact regionSlice_valid _ _ _ r.stackValid (by change _ ≤ 552; decide)
    have apart : (planeRegion (ctrXorStack s)).Disjoint link := by
      rw [← stream_slice]
      exact regions_disjoint_swap (regionSlices_disjoint _ _ _ _ _ r.stackValid (by decide) (by change _ ≤ 552; decide))
    have away := plane_region_outside valid linkValid apart i j
    rw [linkBase, ← sp] at away
    exact away
  · intro i j k
    have away := caller_outside_delta link linkValid _
      (fun h => r.stackKey _ ⟨linkIn _ h, ctr_key_in s r i j k⟩)
    rw [linkBase, ← sp, ← key] at away
    exact away


private structure CtrBatchAddresses (s current : Cpu) (n : Nat) : Prop where
  stack : current.regs.get .rsp = ctrXorStack s
  key : current.regs.get .rbx = s.regs.get .rdi
  source : copySource current = atByte (s.regs.get .rdx) (64 * n)
  target : copyTarget current = atByte (s.regs.get .rcx) (64 * n)
  count : 64 * n + ctrChunkSize current ≤ (s.regs.get .r8).toNat

private theorem ctr_batch_shape {base : Val} {s start : Cpu} {mode : CTRIncrement} {n : Nat}
    (opened : CtrXorEntryResult base s start) (progress : CtrBatchProgress base start (runCtrBatches start mode n) mode n)
    (active : n < ctrBatches start) :
    CtrBatchAddresses s (runCtrBatches start mode n) n ∧ (runCtrBatches start mode n).regs.get .r13 ≠ 0#64 := by
  have size : ctrRemaining start = (s.regs.get .r8).toNat := congrArg BitVec.toNat opened.count
  have more : 64 * n < ctrRemaining start := by unfold ctrBatches at active; omega
  have done : ctrCompleted start n = 64 * n := Nat.min_eq_right more.le
  refine ⟨⟨progress.stack.trans opened.stack, progress.schedule.trans opened.schedule, ?_, ?_, ?_⟩, ?_⟩
  · rw [progress.source, show copySource start = _ from opened.source, done]
  · rw [progress.target, show copyTarget start = _ from opened.target, done]
  · change 64 * n + min 64 (ctrRemaining (runCtrBatches start mode n)) ≤ _
    rw [progress.count, ← size]
    omega
  · intro empty
    have remaining : ctrRemaining (runCtrBatches start mode n) = 0 := congrArg BitVec.toNat empty
    rw [progress.count] at remaining
    omega

private theorem copy_separation_of_regions (base : Val) (s current : Cpu) (mode : CTRIncrement)
    (r : CtrXorLayout base s) (n : Nat) (shape : CtrBatchAddresses s current n)
    (source : copySource (ctrIterationCopy current mode) = copySource current)
    (target : copyTarget (ctrIterationCopy current mode) = copyTarget current)
    (stream : copyStream (ctrIterationCopy current mode) = current.regs.get .rsp)
    (size : ctrCopyCount (ctrIterationCopy current mode) = ctrChunkSize current) :
    CopySeparation (ctrIterationCopy current mode) (ctrCopyCount (ctrIterationCopy current mode)) := by
  have span := shape.count
  have cap : ctrChunkSize current ≤ 64 := Nat.min_le_left _ _
  have targetMember (i : Nat) (fit : i < ctrChunkSize current) :
      (ctrTargetRegion s).Contains (atByte (s.regs.get .rcx) (64 * n + i)) :=
    caller_region_contains_offset _ r.targetValid _ (by change 64 * n + i < (s.regs.get .r8).toNat; omega)
  constructor
  · intro i hi j hj same
    rw [size] at hi hj
    rw [source, target, shape.source, shape.target, atByte_add, atByte_add] at same
    have inside : (ctrSourceRegion s).Contains (atByte (s.regs.get .rdx) (64 * n + i)) :=
      caller_region_contains_offset _ r.sourceValid _ (by change 64 * n + i < (s.regs.get .r8).toNat; omega)
    exact r.sourceTarget _ ⟨inside, same.symm ▸ targetMember j hj⟩
  · intro i hi j hj same
    rw [size] at hi hj
    rw [stream, target, shape.stack, shape.target, atByte_add] at same
    have stable : (planeRegion (ctrXorStack s)).Valid := by
      rw [← stream_slice]; exact regionSlice_valid _ _ _ r.stackValid (by change _ ≤ 552; decide)
    have included : (planeRegion (ctrXorStack s)).Contains (atByte (ctrXorStack s) i) :=
      caller_region_contains_offset _ stable _ (by change i < 64; omega)
    have inside : (ctrStackAllocation s).Contains (atByte (ctrXorStack s) i) :=
      regionSlice_inside _ 424 64 r.stackValid (by change _ ≤ 552; decide) _ ((stream_slice s).symm ▸ included)
    exact r.stackTarget (atByte (ctrXorStack s) i) ⟨inside, same.symm ▸ targetMember j hj⟩

private def CtrReadOnly (base : Val) (s : Cpu) (p : Val) : Prop :=
  (ctrScheduleRegion s).Contains p ∨ (literalRegion base).Contains p

private def CtrReadOnlyFrame (base : Val) (s current : Cpu) : Prop :=
  ∀ p, CtrReadOnly base s p → current.mem.read p = s.mem.read p

private theorem read_only_apart {base : Val} {s : Cpu} (r : CtrXorLayout base s) (p : Val) (h : CtrReadOnly base s p) :
    ¬(ctrStackAllocation s).Contains p ∧ ¬(ctrTargetRegion s).Contains p := by
  rcases h with key | literal
  · exact ⟨fun hit => r.stackKey p ⟨hit, key⟩, fun hit => r.keyTarget p ⟨key, hit⟩⟩
  · exact ⟨fun hit => r.stackLiterals p ⟨hit, literal⟩, fun hit => r.literalsTarget p ⟨literal, hit⟩⟩

attribute [local irreducible] ctrCipherBatch runCtrIteration ctrIterationCopy

set_option maxRecDepth 8192 in
private theorem iteration_keys_of_frame (base : Val) (s current : Cpu) (mode : CTRIncrement) (schedule : AES128Schedule)
    (r : CtrXorLayout base s) (key : current.regs.get .rbx = s.regs.get .rdi)
    (encoded : CtrXorSchedule s schedule) (frame : CtrReadOnlyFrame base s (ctrStaged current mode)) :
    CtrIterationKeys current mode schedule := by
  intro i b
  rw [key]
  have same : encryptReadPlanes (ctrStaged current mode) (s.regs.get .rdi + BitVec.ofNat 64 (64 * i.val)) =
      encryptReadPlanes s (s.regs.get .rdi + BitVec.ofNat 64 (64 * i.val)) := by
    funext j
    apply Mem.readN_congr _ _ _ 8
    intro k fit
    exact frame _ (.inl (ctr_key_in s r i j ⟨k, fit⟩))
  rw [same]
  exact encoded i b

private theorem iteration_preserves_byte {base : Val} {current staged encrypted out : Cpu} {mode : CTRIncrement}
    (effect : CtrIterationEffect base current staged encrypted out mode) (p : Val)
    (off : OutsideCtrBatch current p) (away : ctrChunkSize current ≤ (p - copyTarget current).toNat) :
    out.mem.read p = current.mem.read p := by
  have wrote : out.mem.read p = encrypted.mem.read p := read8_of_cell p (effect.writes.2 p away)
  exact wrote.trans (effect.cipherFrame p off.buffer off.work)

set_option maxRecDepth 8192 in
private theorem iteration_preserves_read_only (base : Val) (s current : Cpu) (mode : CTRIncrement)
    (r : CtrXorLayout base s) (n : Nat) (shape : CtrBatchAddresses s current n)
    (pc : current.rip = ctrXorPC base 0x2c) (live : current.ms = none) (access : CtrIterationAccess base current mode)
    (frame : CtrReadOnlyFrame base s current) : CtrReadOnlyFrame base s (runCtrIteration current mode) := by
  let target := regionSlice (ctrTargetRegion s) (64 * n) (ctrChunkSize current)
  have targetValid : target.Valid := regionSlice_valid _ _ _ r.targetValid shape.count
  have targetInside := regionSlice_inside _ _ _ r.targetValid shape.count
  have targetBase : target.base = copyTarget current := shape.target.symm
  intro p hit
  have apart := read_only_apart r p hit
  have far := loop_outside r shape.stack p apart.1
  have away := caller_outside_delta target targetValid p (fun h => apart.2 (targetInside _ h))
  rw [targetBase] at away
  exact (iteration_preserves_byte (ctr_iteration_effect base current mode live pc access) p far away).trans (frame p hit)

set_option maxRecDepth 8192 in
private theorem iteration_access_frame (base : Val) (s current : Cpu) (mode : CTRIncrement) (schedule : AES128Schedule)
    (r : CtrXorLayout base s) (n : Nat) (shape : CtrBatchAddresses s current n)
    (pc : current.rip = ctrXorPC base 0x2c) (live : current.ms = none) (active : current.regs.get .r13 ≠ 0#64)
    (modeWord : current.mem.readSize .q (ctrModeAddress current) = ctrModeWord mode)
    (image : canonicalSpan base (literalsOffset + literals.size)) (loaded : CtrLiteralsLoaded base s.mem)
    (encoded : CtrXorSchedule s schedule) (frame : CtrReadOnlyFrame base s current) :
    CtrIterationAccess base current mode ∧ CtrIterationKeys current mode schedule ∧
      CtrReadOnlyFrame base s (runCtrIteration current mode) := by
  let staged := ctrStaged current mode
  have exit : canonical (ctrXorPC base 0xd9) = true := image _ (by decide)
  have targets : CtrBatchTargets base := ⟨image _ (by decide), image _ (by decide), image _ (by decide)⟩
  obtain ⟨kept, ready, cursor, stagedFrame⟩ := ctr_stage_result base current mode live pc active modeWord exit targets
  have stagedSP : staged.regs.get .rsp = ctrXorStack s :=
    (kept .rsp (by unfold ctrStageKeeps; decide)).trans shape.stack
  have stagedKey : staged.regs.get .rbx = s.regs.get .rdi :=
    (kept .rbx (by unfold ctrStageKeeps; decide)).trans shape.key
  have outFrame (p : Val) (hit : CtrReadOnly base s p) : OutsideCtrBatch current p :=
    loop_outside r shape.stack p (read_only_apart r p hit).1
  have stagedRead : CtrReadOnlyFrame base s staged := fun p hit =>
    (stagedFrame p (outFrame p hit).buffer).trans (frame p hit)
  have stageLiterals : CtrLiteralsLoaded base staged.mem := fun i =>
    (stagedRead _ (.inr (caller_region_contains_offset _ r.literalsValid _ i.isLt))).trans (loaded i)
  have encrypt := ctr_encrypt_access_of_regions base s staged r stagedSP stagedKey cursor ready image stageLiterals
  obtain ⟨src, dst, stream, count⟩ := ctr_copy_addresses_from_stage base current mode kept ready cursor encrypt
  have copy := copy_separation_of_regions base s current mode r n shape src dst stream count
  let target := regionSlice (ctrTargetRegion s) (64 * n) (ctrChunkSize current)
  have targetValid : target.Valid := regionSlice_valid _ _ _ r.targetValid shape.count
  have targetInside := regionSlice_inside _ _ _ r.targetValid shape.count
  have targetBase : target.base = copyTarget current := shape.target.symm
  have modeAway (j : Fin 8) : ctrChunkSize current ≤ (ctrModeAddress current + BitVec.ofNat 64 j.val - copyTarget current).toNat := by
    have address : ctrModeAddress current = (regionSlice (ctrStackAllocation s) 488 8).base := by
      rw [ctrModeAddress, shape.stack, mode_slice]
    have modeValid := regionSlice_valid (ctrStackAllocation s) 488 8 r.stackValid (by change _ ≤ 552; decide)
    have byte := caller_region_contains_offset _ modeValid j.val j.isLt
    have inside := regionSlice_inside _ 488 8 r.stackValid (by change _ ≤ 552; decide) _ byte
    rw [address, ← targetBase]
    exact caller_outside_delta target targetValid _ (fun h => r.stackTarget _ ⟨inside, targetInside _ h⟩)
  have word : CtrCopyTargets base .word := ⟨image _ (by decide), image _ (by decide)⟩
  have byte : CtrCopyTargets base .byte := ⟨image _ (by decide), image _ (by decide)⟩
  have access : CtrIterationAccess base current mode := ⟨active, modeWord, exit, targets, encrypt, copy, word, byte, modeAway⟩
  have keys := iteration_keys_of_frame base s current mode schedule r shape.key encoded stagedRead
  exact ⟨access, keys, iteration_preserves_read_only base s current mode r n shape pc live access frame⟩

private theorem xor_stack_outside {base : Val} {s : Cpu} (r : CtrXorLayout base s) (p : Val)
    (off : ¬(ctrStackAllocation s).Contains p) (start size : Nat) (fit : start + size ≤ 552) :
    size ≤ (p - (regionSlice (ctrStackAllocation s) start size).base).toNat :=
  caller_outside_delta _ (regionSlice_valid _ _ _ r.stackValid fit) p
    (fun hit => off (regionSlice_inside _ _ _ r.stackValid fit p hit))

set_option maxRecDepth 8192 in
private theorem ctr_batches_of_regions (base : Val) (s start : Cpu) (mode : CTRIncrement) (schedule : AES128Schedule)
    (r : CtrXorLayout base s) (opened : CtrXorEntryResult base s start)
    (modeArg : s.regs.get .r9 = ctrModeWord mode)
    (image : canonicalSpan base (literalsOffset + literals.size)) (loaded : CtrLiteralsLoaded base s.mem)
    (encoded : CtrXorSchedule s schedule) (initial : CtrReadOnlyFrame base s start) :
    CtrBatchesAccess base start mode schedule (ctrBatches start) := by
  have prefixes (n : Nat) (bound : n ≤ ctrBatches start) :
      (∀ i < n, CtrIterationAccess base (runCtrBatches start mode i) mode ∧
        CtrIterationKeys (runCtrBatches start mode i) mode schedule) ∧
      CtrReadOnlyFrame base s (runCtrBatches start mode n) := by
    induction n with
    | zero => exact ⟨fun _ fit => by omega, initial⟩
    | succ n ih =>
      obtain ⟨earlier, frame⟩ := ih (by omega)
      let current := runCtrBatches start mode n
      have moved := ctr_batches_effect base start mode n opened.live opened.pc (opened.mode.trans modeArg)
        (fun i hit => (earlier i hit).1)
      obtain ⟨shape, active⟩ := ctr_batch_shape opened moved (by omega)
      obtain ⟨access, keys, frameAfter⟩ := iteration_access_frame base s current mode schedule r n shape moved.pc
        moved.live active moved.modeWord image loaded encoded frame
      refine ⟨?_, ?_⟩
      · intro i hi
        by_cases old : i < n
        · exact earlier i old
        · have equal : i = n := by omega
          subst i
          exact ⟨access, keys⟩
      · change CtrReadOnlyFrame base s (runCtrIteration current mode)
        exact frameAfter
  have all := (prefixes (ctrBatches start) (Nat.le_refl _)).1
  exact ⟨fun i fit => (all i fit).1, fun i fit => (all i fit).2⟩

attribute [local irreducible] ctrXorStart

set_option maxRecDepth 8192 in
theorem ctr_xor_separation_of_regions (base : Val) (s : Cpu) (mode : CTRIncrement) (schedule : AES128Schedule)
    (live : s.ms = none) (pc : s.rip = ctrXorPC base 0) (r : CtrXorLayout base s)
    (modeArg : s.regs.get .r9 = ctrModeWord mode)
    (image : canonicalSpan base (literalsOffset + literals.size)) (loaded : CtrLiteralsLoaded base s.mem)
    (encoded : CtrXorSchedule s schedule) :
    CtrXorLeafAccess base s mode schedule := by
  let start := ctrXorStart s
  have saveOutside (p : Val) (away : ¬(ctrStackAllocation s).Contains p) : 48 ≤ (p - savedBase s).toNat := by
    have off := xor_stack_outside r _ away 496 56 (by decide)
    rw [saved_slice] at off
    exact Nat.le_trans (by decide : 48 ≤ 56) off
  have modeOutside (p : Val) (away : ¬(ctrStackAllocation s).Contains p) : 8 ≤ (p - (ctrXorStack s + 64#64)).toNat := by
    have off := xor_stack_outside r _ away 488 8 (by decide)
    rw [mode_slice] at off
    exact off
  have counterOutside (i : Fin 16) : ¬(ctrStackAllocation s).Contains (s.regs.get .rsi + BitVec.ofNat 64 i.val) :=
    fun hit => r.stackCounter _ ⟨hit, caller_region_contains_offset _ r.counterValid i.val i.isLt⟩
  have counter : CtrCounterRead s := ⟨fun i => saveOutside _ (counterOutside i), fun i => modeOutside _ (counterOutside i)⟩
  have opened := ctr_xor_entry_effect base s live pc counter
  have size : ctrRemaining start = (s.regs.get .r8).toNat := congrArg BitVec.toNat opened.count
  have payload : CtrPayloadSeparation start := by
    constructor
    · intro i fit
      rw [size] at fit
      rw [show copySource start = _ from opened.source]
      exact loop_outside r opened.stack _ (fun h => r.stackSource _ ⟨h,
        caller_region_contains_offset _ r.sourceValid i fit⟩)
    · intro i fit
      rw [size] at fit
      rw [show copyTarget start = _ from opened.target]
      exact loop_outside r opened.stack _ (fun h => r.stackTarget _ ⟨h,
        caller_region_contains_offset _ r.targetValid i fit⟩)
    · intro i fit
      rw [size] at fit ⊢
      rw [show copySource start = _ from opened.source, show copyTarget start = _ from opened.target]
      exact region_byte_outside r.sourceValid r.targetValid r.sourceTarget i fit
  have frame : CtrReadOnlyFrame base s start := by
    intro p hit
    have away := (read_only_apart r p hit).1
    rw [opened.memory, store64_outside _ _ _ _ (modeOutside p away)]
    exact encrypt4_pushes_outside s p (saveOutside p away)
  have batches := ctr_batches_of_regions base s start mode schedule r opened modeArg image loaded encoded frame
  refine ⟨counter, payload, batches, image _ (by decide), ?_, ?_⟩
  · intro i fit
    have onSource := caller_region_contains_offset _ r.sourceValid i fit
    have off := xor_stack_outside r _ (fun h => r.stackSource _ ⟨h, onSource⟩) 424 120 (by decide)
    rw [frame_slice] at off
    exact off
  · intro i j
    let saved := regionSlice (ctrStackAllocation s) 496 56
    have valid : saved.Valid := regionSlice_valid _ _ _ r.stackValid (by change _ ≤ 552; decide)
    have inside := regionSlice_inside _ 496 56 r.stackValid (by change _ ≤ 552; decide)
    have off := region_byte_outside valid r.targetValid (disjoint_subsets r.stackTarget inside (fun _ h => h))
      (8 * i.val + j.val) (by change _ < 56; have := i.isLt; have := j.isLt; omega)
    change _ ≤ ((regionSlice (ctrStackAllocation s) 496 56).base + BitVec.ofNat 64 (8 * i.val + j.val) -
      (ctrTargetRegion s).base).toNat at off
    rw [saved_slice, BitVec.ofNat_add, ← BitVec.add_assoc] at off
    exact off

end Crypto.AES128CTR.X86_64
