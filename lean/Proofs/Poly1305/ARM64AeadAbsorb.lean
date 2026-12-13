import Proofs.Poly1305.ARM64AeadKey
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (copy_offset_distance regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_outside writeWords_word)

def aeadKeyWords (call : Arm64.State) (block : Arm64.Memory) : KeyWords :=
  readKeyWords block (aeadWorkspace call)

def aeadAbsorbFloor (s : Arm64.State) : Word := aeadWorkspace s - 16#64

theorem aead_absorb_floor (s : Arm64.State) :
    aeadAbsorbFloor s = (aeadStack s).base + 192#64 := by
  rw [aeadAbsorbFloor, aead_workspace, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem aead_state_address (s : Arm64.State) : aeadStatePtr s = (aeadStack s).base + 272#64 := by
  rw [aeadStatePtr, aead_workspace, BitVec.add_assoc]
  rfl

structure AeadAccumulator (origin : Arm64.State) (key : KeyWords) (acc : Nat) (s : Arm64.State) : Prop where
  initialKey : ∀ i, 3 ≤ i → i < 8 →
    s.mem.read64 (aeadStatePtr origin + BitVec.ofNat 64 (8 * i)) = initWord key i
  exactValue : stateAccumulator s.mem (aeadStatePtr origin) = acc
  reduced : acc < 4 * radix ^ 2 + radix

theorem AeadKeyState.accumulator {base mode call block out}
    (ready : AeadKeyState base mode call block out) : AeadAccumulator call.cpu (aeadKeyWords call.cpu block) 0 out := by
  have words (i : Nat) (hi : i < 8) :
      out.mem.read64 (aeadStatePtr call.cpu + BitVec.ofNat 64 (8 * i)) = initWord (aeadKeyWords call.cpu block) i := by
    rw [ready.state]
    exact initStateMemory_limb _ _ _ i hi
  refine ⟨fun i _ hi => words i hi, ?_, by decide⟩
  rw [stateAccumulator, show out.mem.read64 (aeadStatePtr call.cpu) = 0#64 by simpa [initWord] using words 0 (by decide),
    show out.mem.read64 (aeadStatePtr call.cpu + 8#64) = 0#64 by simpa [initWord] using words 1 (by decide),
    show out.mem.read64 (aeadStatePtr call.cpu + 16#64) = 0#64 by simpa [initWord] using words 2 (by decide)]
  rfl

theorem AeadAccumulator.keep_memory {origin key acc s t}
    (state : AeadAccumulator origin key acc s) (memory : t.mem = s.mem) :
    AeadAccumulator origin key acc t := by
  exact ⟨fun i hi hj => memory.symm ▸ state.initialKey i hi hj, memory.symm ▸ state.exactValue, state.reduced⟩

theorem aead_control_canWrite {base mode s events} (call : AeadInvocation base mode)
    (run : AeadReplay base call.cpu events s) (sp : s.sp = aeadWorkspace call.cpu) :
    s.mem.canWrite s.sp 8 = true ∧ s.mem.canWrite (s.sp + 8#64) 8 = true := by
  rw [sp, aead_workspace, BitVec.add_assoc]
  exact ⟨(run.keeps_write _ _).trans (call.stack_canWrite 208 8 (by decide)),
    (run.keeps_write _ _).trans (call.stack_canWrite 216 8 (by decide))⟩

theorem aead_control_outside (m : Arm64.Memory) (sp count p : Word) (away : 16 ≤ (p - sp).toNat) :
    (aeadControlMemory m sp count).cells p = m.cells p :=
  writeWords_outside _ _ _ 2 _ away

theorem aead_control_away (s : Arm64.State) (p : Word)
    (outside : 224 ≤ (p - (aeadStack s).base).toNat) : 16 ≤ (p - aeadWorkspace s).toNat := by
  rw [aead_workspace, copy_offset_distance _ _ 208 (by omega)]
  omega

theorem AeadAccumulator.keep_control {origin key acc s t count}
    (state : AeadAccumulator origin key acc s) (sp : s.sp = aeadWorkspace origin)
    (mem : t.mem = aeadControlMemory s.mem s.sp count) : AeadAccumulator origin key acc t := by
  have words (i : Nat) (hi : i < 8) :
      t.mem.read64 (aeadStatePtr origin + BitVec.ofNat 64 (8 * i)) =
        s.mem.read64 (aeadStatePtr origin + BitVec.ofNat 64 (8 * i)) := by
    apply read64_eq_of_cells
    intro j
    rw [mem]
    apply aead_control_outside
    rw [sp, aeadStatePtr, BitVec.add_assoc, BitVec.add_assoc, address_delta]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have := j.isLt
    omega
  refine ⟨fun i lo hi => (words i hi).trans (state.initialKey i lo hi), ?_, state.reduced⟩
  have low := words 0 (by decide)
  simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at low
  rw [stateAccumulator, low, words 1 (by decide), words 2 (by decide)]
  exact state.exactValue

theorem aead_control_count {id : CallId} {original s : Arm64.State} {m : Arm64.Memory} {n : Word}
    (p : s.readReg64 .x2 = original.sp) (mem : s.mem = aeadControlMemory m original.sp n) :
    blocksCountWord (id.enter s) = n := by
  rw [blocksCountWord, id.gpr s 2#5 (by decide), id.memory, p, mem]
  simpa [aeadControlMemory] using writeWords_word m original.sp (fun i => if i = 0 then n else 1#64)
    2 0 (by decide) (by decide)

theorem aead_control_pad {id : CallId} {original s : Arm64.State} {m : Arm64.Memory} {n : Word}
    (p : s.readReg64 .x2 = original.sp) (mem : s.mem = aeadControlMemory m original.sp n) :
    blocksPadWord (id.enter s) = 1#64 := by
  rw [blocksPadWord, id.gpr s 2#5 (by decide), id.memory, p, mem]
  exact writeWords_word m original.sp (fun i => if i = 0 then n else 1#64) 2 1 (by decide) (by decide)

theorem AeadReplay.callReady {base mode s events} (call : AeadInvocation base mode)
    (prior : AeadReplay base call.cpu events s) (id : CallId)
    (pc : s.pc = id.site.caller.address base + BitVec.ofNat 64 id.site.offset)
    (live : s.status = .Running) (caller : id.site.caller ∈ aeadRoutines mode)
    (callee : id.site.callee ∈ aeadRoutines mode) : CallReady base id s :=
  ⟨pc, live, prior.keeps_code _ (call.code _ caller), prior.keeps_code _ (call.code _ callee)⟩

private theorem outside_state (s : Arm64.State) (i : Nat) (hi : i < 64) :
    16 ≤ (aeadStatePtr s + BitVec.ofNat 64 i - aeadAbsorbFloor s).toNat := by
  have distance : aeadStatePtr s + BitVec.ofNat 64 i - aeadAbsorbFloor s =
      80#64 + BitVec.ofNat 64 i := by
    rw [aeadStatePtr, aeadAbsorbFloor, BitVec.add_assoc, BitVec.sub_eq_add_neg _ 16#64,
      bv_add_sub_add_left, BitVec.sub_eq_add_neg, BitVec.neg_neg]
    calc
      64#64 + BitVec.ofNat 64 i + 16#64 = (64#64 + 16#64) + BitVec.ofNat 64 i := by ac_rfl
      _ = 80#64 + BitVec.ofNat 64 i := rfl
  rw [distance]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem aead_absorb_call {base mode s first key acc n source} (call : AeadInvocation base mode)
    (prior : AeadReplay base call.cpu first s) (id : CallId) (ready : CallReady base id s) (kind : id.site.callee = .absorb)
    (state : AeadAccumulator call.cpu key acc s) (stack : s.sp = aeadWorkspace call.cpu)
    (arg0 : s.readReg64 .x0 = aeadStatePtr call.cpu) (arg1 : s.readReg64 .x1 = source)
    (arg2 : s.readReg64 .x2 = s.sp) (count : blocksInputCount (id.enter s) = n)
    (pad : blocksPadWord (id.enter s) = 1#64)
    (sourceRead : ∀ i w, i + w ≤ n → s.mem.canRead (source + BitVec.ofNat 64 i) w = true)
    (sourceAway : ∀ i < n, 16 ≤ (source + BitVec.ofNat 64 i - aeadAbsorbFloor call.cpu).toNat) :
    ∃ out events, AeadReplay base call.cpu (first ++ events) out ∧
      ReturnedCall base id s out events ∧ events.length ≤ 90 * n + 13 ∧
      AeadAccumulator call.cpu key
        (nativeAbsorb (initWord key 3).toNat (initWord key 4).toNat acc (messageChunks (messageAt s.mem source n)) true) out ∧
      (∀ p, 16 ≤ (p - aeadAbsorbFloor call.cpu).toNat → 24 ≤ (p - aeadStatePtr call.cpu).toNat →
        out.mem.cells p = s.mem.cells p) ∧
      DecodedCallBody base id s (blocksPath (blocksInputCount (id.enter s))) out events := by
  let entered := id.enter s
  have p0 : entered.readReg64 .x0 = aeadStatePtr call.cpu := (id.statePointer s).trans arg0
  have p1 : entered.readReg64 .x1 = source := (id.secondArgument s).trans arg1
  have p2 : blocksInputCount entered = n := count
  have ctrl : entered.readReg64 .x2 = aeadWorkspace call.cpu := by
    rw [id.gpr s 2#5 (by decide), arg2, stack]
  have mem : entered.mem = s.mem := id.memory s
  have scratch : stackFloor entered = aeadAbsorbFloor call.cpu := by
    rw [stackFloor, id.stack, stack, aeadAbsorbFloor]
  have item (i : Nat) (lo : 3 ≤ i) (hi : i < 8) : limb entered i = initWord key i := by
    rw [limb, mem, p0]
    exact state.initialKey i lo hi
  have sp : (stackFloor entered).toNat % 16 = 0 := by
    rw [scratch, aeadAbsorbFloor, aeadWorkspace, BitVec.sub_sub]
    exact aead_frame_aligned _ call.stackAlign 272 (by decide)
  have entry : BlocksEntry entered true := by
    refine ⟨⟨?_, ?_, ?_, ?_, sp⟩, pad, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [mem, p0, aead_state_address, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact prior.keeps_read _ _ (call.stack_canRead (272 + 8 * i) 8 (by omega))
    · intro i hi
      rw [mem, p0, aead_state_address, BitVec.add_assoc, ← BitVec.ofNat_add, prior.keeps_write]
      exact call.stack_canWrite (272 + 8 * i) 8 (by omega)
    · rw [mem, ctrl, aead_workspace]
      exact prior.keeps_read _ _ (call.stack_canRead 208 8 (by decide))
    · rw [mem, ctrl, aead_workspace, BitVec.add_assoc]
      exact prior.keeps_read _ _ (call.stack_canRead 216 8 (by decide))
    · rw [mem, p0, state.exactValue]; exact state.reduced
    · rw [item 3 (by decide) (by decide)]; exact clampLow_lt _
    · rw [item 4 (by decide) (by decide)]; exact clampHigh_lt _
    · rw [item 4 (by decide) (by decide)]; exact clampHigh_divisible _
    · rw [item 5 (by decide) (by decide), item 4 (by decide) (by decide)]; exact clampHigh_scaled _
    · intro i w hi
      rw [mem, scratch, aead_absorb_floor, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact prior.keeps_read _ _ (call.stack_canRead (192 + i) w (by omega))
    · intro i w hi
      rw [mem, scratch, aead_absorb_floor, BitVec.add_assoc, ← BitVec.ofNat_add, prior.keeps_write]
      exact call.stack_canWrite (192 + i) w (by omega)
    · intro i w hi
      rw [mem, p1, p2] at *
      exact sourceRead i w hi
    · intro i hi
      rw [p1, scratch]
      exact sourceAway i (p2 ▸ hi)
    · intro i hi
      rw [p0, scratch]
      exact outside_state _ _ hi
  obtain ⟨out, events, replay, cost, effect, body⟩ := blocks_call id s ready kind true entry
  have same (p : Word) (a : 16 ≤ (p - aeadAbsorbFloor call.cpu).toNat)
      (b : 24 ≤ (p - aeadStatePtr call.cpu).toNat) : out.mem.cells p = s.mem.cells p := by
    simpa only [scratch, p0, mem] using effect.frame p (scratch.symm ▸ a) (p0.symm ▸ b)
  have value := effect.exactAccumulator
  rw [item 3 (by decide) (by decide), item 4 (by decide) (by decide), p0, p1, p2, mem, state.exactValue] at value
  refine ⟨out, events, prior.append (.poly replay.replay), replay, p2 ▸ cost, ⟨?_, value, ?_⟩, same, body⟩
  · intro i lo hi
    rw [← state.initialKey i lo hi]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h := j.isLt
    apply same
    · exact outside_state _ _ (by omega)
    · rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * i + j.val < 2 ^ 64)]
      omega
  · rw [← value, ← p0]
    exact effect.reduced

end Crypto.Poly1305.ARM64
