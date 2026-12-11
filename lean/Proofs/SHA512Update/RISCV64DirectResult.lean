import Proofs.SHA512Update.RISCV64DirectAdmission
import Proofs.SHA512Update.RISCV64FreshDirect
import Proofs.SHA512Blocks.RISCV64OrdinaryUpdateReturn

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (execute aligned_add savedBase)
open Crypto.SHA512Block.RISCV64 (seedUpdateInput wordOffset)
open Crypto.SHA512Blocks.RISCV64 (Subcall returned snapshot localBase outsideFrame)
open Crypto.SHA512Blocks.RISCV64.Caller
  (tailEnd tailReturned fullBuffersCode bufferEffect directEntry directCall_effect subcallKeepsOutside)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace BorrowedPhase)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.SHA512Update.ARM64 (readInput StateMatches read_chain_word)
open Crypto.Reference.SHA512Update (pending count chain tail ethLibChain updateByteList seeded_chain_agrees
  segmentBytes seeded_chain_from_segments tail_from_payload payload_remainder refillBlockCount refillSize pending_remainder)
open Crypto.Reference.SHA512Blocks (readState compressBlocks readBlocks sha512Blocks)
open Crypto.ChaCha20 (readBytes)

def freshCount (s : CPU) := messageCount s >>> 7
def freshBytes (s : CPU) := 128 * (freshCount s).toNat
def freshResidual (s : CPU) := (messageCount s).toNat % 128
def freshCore (s : CPU) := directTarget (afterGate s)
def freshEnd (s : CPU) := returned (freshCore s) (freshCount s).toNat
attribute [local irreducible] returned

theorem freshCount_nat (s : CPU) : (freshCount s).toNat = (messageCount s).toNat / 128 := by
  rw [freshCount, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem freshBytes_val (s : CPU) : freshCount s <<< 7 = BitVec.ofNat 64 (freshBytes s) := by
  apply BitVec.eq_of_toNat_eq
  rw [show freshBytes s = 128 * ((messageCount s).toNat / 128) by rw [freshBytes, freshCount_nat],
    freshCount, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat]
  change (((messageCount s).toNat / 128) * 128) % 2^64 = (128 * ((messageCount s).toNat / 128)) % 2^64
  rw [Nat.mul_comm]

theorem fresh_partition (s : CPU) : freshBytes s + freshResidual s = (messageCount s).toNat := by
  rw [freshBytes, freshCount_nat, freshResidual]
  omega

theorem CallerMemory.dispatch_preserves {base s phase message extent index}
    (c : CallerMemory base s message extent) (g : DirectSite base s phase message index)
    (p : Addr) (away : ¬ (regionSlice (stackRegion s) 856 8).Contains p) :
    (directTarget phase).mem.cells p = phase.mem.cells p := by
  have prep := bufferEffect phase
  have wrote (t : CPU) : (directEntry t).mem = t.mem.write64 (t.reg 2#5 + 104#64) (t.reg 12#5) := by
    simp (config := {decide := true}) [directEntry, Crypto.SHA512Blocks.RISCV64.Caller.directCallCode,
      Crypto.SHA512Blocks.RISCV64.Caller.storeCount, Crypto.SHA512Blocks.RISCV64.Caller.pointCount,
      Crypto.SHA512Blocks.RISCV64.Caller.countDispatch, execute, Crypto.SHA512Block.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.write, CPU.reg, Crypto.RISCV64.Width.store]
  have slot : (directPrepared phase).reg 2#5 + 104#64 = (regionSlice (stackRegion s) 856 8).base := by
    rw [show (directPrepared phase).reg 2#5 = _ from prep.2.1, g.stack]
    change s.reg 2#5 - 112#64 + 104#64 = s.reg 2#5 - 864#64 + 856#64
    bv_omega
  rw [show (directTarget phase).mem = _ from wrote (directPrepared phase), show (directPrepared phase).mem = _ from prep.2.2.2.2.2, slot]
  exact Crypto.SHA512Blocks.RISCV64.Caller.preservesOtherWord _ _ _ _
    (caller_outside_delta _ (regionSlice_valid _ _ _ c.stack_valid (by change 864 ≤ 864; decide)) p away)

theorem CallerMemory.direct_preserves {base s phase message extent index}
    (c : CallerMemory base s message extent) (g : DirectSite base s phase message index)
    (d : DirectPlacement phase) (p : Addr)
    (noFrame : ¬ (regionSlice (stackRegion s) 0 752).Contains p)
    (noSlot : ¬ (regionSlice (stackRegion s) 856 8).Contains p)
    (noHash : ¬ (regionSlice (contextRegion s) 0 64).Contains p) :
    (returned (directTarget phase) (phase.reg 12#5).toNat).mem.cells p = phase.mem.cells p := by
  have e := direct_entry g.pc
  have frameBase : localBase (directTarget phase) = (regionSlice (stackRegion s) 0 752).base := by
    change (directTarget phase).reg 2#5 - 752#64 = s.reg 2#5 - 864#64 + 0#64
    rw [e.stack, g.stack, BitVec.sub_sub, BitVec.add_zero]
    rfl
  have outFrame : outsideFrame (directTarget phase) p := by
    unfold outsideFrame
    rw [frameBase]
    exact caller_outside_delta _ (regionSlice_valid _ _ _ c.stack_valid (by change 752 ≤ 864; decide)) p noFrame
  have outHash : 64 ≤ (p - (directTarget phase).reg 10#5).toNat := by
    rw [e.context, g.context]
    have bound := caller_outside_delta _ (regionSlice_valid _ _ _ c.context_valid (by change 64 ≤ 200; decide)) p noHash
    simpa only [regionSlice, contextRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using bound
  exact (subcallKeepsOutside d.core p outFrame outHash).trans (c.dispatch_preserves g p noSlot)

structure FreshDirect (base : Addr) (s : CPU) (message : Crypto.Reference.ByteList) (extent : Nat) : Prop where
  dispatch : DirectPlacement (afterGate s)
  core : Subcall (freshCore s) (freshCount s)
  tail : TailSite base s (freshEnd s) message (freshBytes s) (freshResidual s)
  replay : BorrowedPhase (updateScope base s extent).protected s (freshEnd s)
  coreState : (snapshot (freshCore s) (freshCount s)).state = readBytes s.mem (s.reg 10#5) 64
  coreData : (snapshot (freshCore s) (freshCount s)).data = segmentBytes message.bytes.data 0 (freshBytes s)
  stable : ∀ p, ¬ (regionSlice (stackRegion s) 0 752).Contains p →
    ¬ (regionSlice (stackRegion s) 856 8).Contains p → ¬ (regionSlice (contextRegion s) 0 64).Contains p →
    (freshEnd s).mem.cells p = (described s).mem.cells p

set_option maxRecDepth 8192 in
attribute [local irreducible] afterGate described directTarget directPrepared opened in
set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency true in
theorem CallerMemory.fresh_direct {base s message extent}
    (c : CallerMemory base s message extent) (fresh : fill s = 0#64) (active : freshCount s ≠ 0#64) :
    FreshDirect base s message extent := by
  let phase := afterGate s
  let core := freshCore s
  let stage := freshEnd s
  let q := freshCount s
  let ctx := s.reg 10#5
  have go := gate_from_fresh (scope := updateScope base s extent) c.opening fresh (c.fresh_gate_admission fresh)
  obtain ⟨front, cursor, stack, context, source, length, number⟩ := go
  obtain ⟨_, path⟩ := BorrowedPhase.fromPoly (front c.permissions)
  have src : phase.reg 9#5 = s.reg 11#5 + BitVec.ofNat 64 message.offset := source.trans c.payload_source
  have total := (fresh_partition s).trans c.payload_count
  have directSite : DirectSite base s phase message 0 := by
    refine ⟨cursor.trans (congrArg (base + ·) (if_neg active)), stack, context, ?_, ?_,
      fun h => active (number.symm.trans h), ?_⟩
    · simpa only [Nat.add_zero] using src
    · rw [src]
      apply aligned_add _ _ c.descriptorAligned
      rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
      exact c.layout.2.1
    · rw [Nat.zero_add, number]
      change freshBytes s ≤ message.bytes.size
      omega
  have d := c.direct_admission directSite path
  have e := direct_entry directSite.pc
  have nEq : phase.reg 12#5 = q := number
  have launched : Subcall core q := (congrArg (Subcall core) nEq).mp d.core
  obtain ⟨ev, native, _, _⟩ := direct_compression_matched d d (c.permissions.preserved path.permissions)
    (c.permissions.preserved path.permissions) ⟨rfl, fun _ _ => rfl⟩
  have tailPath : BorrowedSailTrace (updateScope base s extent).protected phase ev stage :=
    (congrArg (fun v : Addr => BorrowedSailTrace (updateScope base s extent).protected phase ev (returned core v.toNat)) nEq).mp native
  have mem : phase.mem = (described s).mem := by
    simpa only [phase, afterGate] using (Crypto.SHA512Blocks.RISCV64.Caller.gateEffect (described s)).2.2.2.2.2.1
  have stable (p : Addr) (noFrame : ¬ (regionSlice (stackRegion s) 0 752).Contains p)
      (noSlot : ¬ (regionSlice (stackRegion s) 856 8).Contains p)
      (noHash : ¬ (regionSlice (contextRegion s) 0 64).Contains p) :
      stage.mem.cells p = (described s).mem.cells p := by
    have h := c.direct_preserves directSite d p noFrame noSlot noHash
    change (returned core (phase.reg 12#5).toNat).mem.cells p = phase.mem.cells p at h
    exact (Eq.trans (congrArg (fun v : Addr => (returned core v.toNat).mem.cells p) nEq.symm) h).trans
      (congrArg (fun m : Arm64.Memory => m.cells p) mem)
  have release := launched.abi
  have prep : (directPrepared phase).reg 8#5 = phase.reg 8#5 ∧
      (directPrepared phase).reg 18#5 = phase.reg 18#5 ∧
      (directPrepared phase).reg 9#5 = phase.reg 9#5 + (phase.reg 12#5 <<< 7) := by
    simpa only [directPrepared] using direct_buffers_keep phase
  have keep : core.reg 8#5 = (directPrepared phase).reg 8#5 ∧ core.reg 18#5 = (directPrepared phase).reg 18#5 ∧
      core.reg 9#5 = (directPrepared phase).reg 9#5 := by
    simpa only [core, freshCore, phase, directTarget] using direct_call_keep (directPrepared phase)
  have view : TailSite base s stage message (freshBytes s) (freshResidual s) := by
    refine ⟨release.pc.trans e.ret, (release.saved 1).trans (keep.1.trans (prep.1.trans context)),
      release.stack.trans (e.stack.trans stack), ?_, ?_, total.le, Nat.mod_lt _ (by decide), ?_⟩
    · have h := (release.saved 2).trans (keep.2.2.trans prep.2.2)
      rw [src, number, show messageCount s >>> 7 <<< 7 = _ from freshBytes_val s, BitVec.add_assoc, ← BitVec.ofNat_add] at h
      exact h
    · have h := (release.saved 3).trans (keep.2.1.trans (prep.2.1.trans length))
      rw [show stage.reg 18#5 = _ from h]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (127#64).toNat = 2^7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        BitVec.toNat_ofNat]
      change freshResidual s = freshResidual s % 2^64
      exact (Nat.mod_eq_of_lt ((Nat.mod_lt (messageCount s).toNat (by decide : 0 < 128)).trans
        (by decide : 128 < 2^64))).symm
    · intro i
      have sp : stage.reg 2#5 = savedBase s := release.stack.trans (e.stack.trans stack)
      rw [sp, ← c.saved_word i]
      apply read64_eq_of_cells
      intro j
      let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
      let saved := regionSlice (stackRegion s) 752 104
      have sf : 752 + 104 ≤ (stackRegion s).bytes := by change 856 ≤ 864; decide
      have atSaved : saved.base = savedBase s := by
        change s.reg 2#5 - 864#64 + 752#64 = s.reg 2#5 - 112#64
        bv_omega
      have inside : saved.Contains p := by
        unfold p
        rw [← atSaved, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_contains_offset _ (regionSlice_valid _ _ _ c.stack_valid sf) _
          (by change 8 * i.val + j.val < 104; have := i.isLt; have := j.isLt; omega)
      exact stable p
        (fun h => regionSlices_disjoint _ _ _ _ _ c.stack_valid (by decide : 0 + 752 ≤ 752) sf p ⟨h, inside⟩)
        (fun h => regionSlices_disjoint _ _ _ _ _ c.stack_valid (by decide : 752 + 104 ≤ 856)
          (by change 864 ≤ 864; decide) p ⟨inside, h⟩)
        (fun h => c.contextStack p ⟨regionSlice_inside _ _ _ c.context_valid (by change 64 ≤ 200; decide) p h,
          regionSlice_inside _ _ _ c.stack_valid sf p inside⟩)
  have payload (p : Addr) (inside : (descriptorRegion s extent).Contains p) : core.mem.cells p = s.mem.cells p := by
    have noFrame : ¬ (stackRegion s).Contains p := fun h => c.stackDescriptor p ⟨h, inside⟩
    have noCtx : ¬ (contextRegion s).Contains p := fun h => c.contextDescriptor p ⟨h, inside⟩
    have call : core.mem.cells p = phase.mem.cells p := c.dispatch_preserves directSite p (fun h => noFrame
      (regionSlice_inside _ _ _ c.stack_valid (by change 864 ≤ 864; decide) p h))
    exact (call.trans (congrArg (fun m : Arm64.Memory => m.cells p) mem)).trans
      (described_cells c.opening p (c.save_gap p noFrame) (c.count_gap p noCtx))
  have coreState : (snapshot core q).state = readBytes s.mem ctx 64 := by
    change readBytes core.mem (core.reg 10#5) 64 = _
    rw [show core.reg 10#5 = _ from e.context, context]
    apply Vector.ext
    intro i hi
    apply UInt8.toBitVec_inj.mp
    simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]
    apply read8_of_cell
    let p := ctx + BitVec.ofNat 64 i
    let hash := regionSlice (contextRegion s) 0 64
    have hf : 0 + 64 ≤ (contextRegion s).bytes := by change 64 ≤ 200; decide
    have atHash : hash.Contains p := by
      have h := caller_region_contains_offset hash (regionSlice_valid _ _ _ c.context_valid hf) i hi
      rw [show hash.base = ctx from BitVec.add_zero _] at h
      exact h
    have onCtx := regionSlice_inside _ _ _ c.context_valid hf p atHash
    have noFrame : ¬ (stackRegion s).Contains p := fun h => c.contextStack p ⟨onCtx, h⟩
    have call : core.mem.cells p = phase.mem.cells p := c.dispatch_preserves directSite p (fun h => noFrame
      (regionSlice_inside _ _ _ c.stack_valid (by change 864 ≤ 864; decide) p h))
    have countGap : 8 ≤ (p - (ctx + 64#64)).toNat := caller_outside_delta (regionSlice (contextRegion s) 64 8)
      (regionSlice_valid _ _ _ c.context_valid (by change 72 ≤ 200; decide)) p
      (fun h => regionSlices_disjoint _ _ _ _ _ c.context_valid (by decide : 0 + 64 ≤ 64)
        (by change 72 ≤ 200; decide) p ⟨atHash, h⟩)
    exact (call.trans (congrArg (fun m : Arm64.Memory => m.cells p) mem)).trans
      (described_cells c.opening p (c.save_gap p noFrame) countGap)
  have coreData : (snapshot core q).data = segmentBytes message.bytes.data 0 (freshBytes s) := by
    change readBytes core.mem (core.reg 11#5) (128 * q.toNat) = _
    rw [show core.reg 11#5 = _ from e.data, src]
    apply Vector.ext
    intro i hi
    apply UInt8.toBitVec_inj.mp
    have bound : i < message.bytes.size := by change i < freshBytes s at hi; omega
    have place : (descriptorRegion s extent).Contains (s.reg 11#5 + BitVec.ofNat 64 (message.offset + i)) := by
      apply caller_region_contains_offset _ c.descriptor_valid
      change message.offset + i < extent
      have a := c.layout.2.2.1
      have b := c.layout.2.2.2
      have f := c.fits
      omega
    have right : (segmentBytes message.bytes.data 0 (freshBytes s))[i]'(by exact hi) = message.bytes.data[i]! := by
      simp only [segmentBytes, Vector.getElem_ofFn, Nat.zero_add]
    refine Eq.trans ?_ (congrArg UInt8.toBitVec right).symm
    rw [getElem!_pos message.bytes.data i bound]
    simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [read8_of_cell _ (payload _ place)]
    have original := c.encoded.bytes ⟨i, bound⟩
    change _ = message.bytes[i]!.toBitVec at original
    rw [getElem!_pos message.bytes i bound] at original
    exact original
  exact ⟨d, launched, view, ⟨_, path.append tailPath⟩, coreState, coreData, stable⟩

end Crypto.SHA512Update.RISCV64
