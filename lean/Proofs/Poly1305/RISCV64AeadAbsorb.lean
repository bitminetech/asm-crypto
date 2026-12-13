import Proofs.Poly1305.RISCV64AeadInit
import Proofs.Poly1305.AeadState

namespace Crypto.Poly1305.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Reg Access)
open Crypto.ARM64.Imported (address_delta bv_add_sub_add_left)

def aeadAbsorbFloor (s : CPU) : Word := (aeadStack s).base + 240#64

theorem sub_stack_offset (base : Word) (i j off : Nat) (fits : i + j < 2 ^ 64)
    (known : off < 2 ^ 64) :
    (base + BitVec.ofNat 64 i + BitVec.ofNat 64 j - (base + BitVec.ofNat 64 off)).toNat =
      (2 ^ 64 - off + (i + j)) % 2 ^ 64 := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv_add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt known, Nat.mod_eq_of_lt fits]

structure AeadBlocksOperands {base mode} (call : AeadInvocation base mode) (label : CallLabel)
    (s : CPU) (source : Word) (n : Nat) : Prop where
  pc : s.pc = callPC base label
  stack : s.reg 2#5 = aeadWorkspace call.cpu
  state : s.reg 10#5 = aeadStatePtr call.cpu
  ptr : s.reg 11#5 = source
  control : s.reg 12#5 = aeadWorkspace call.cpu
  count : blocksInputCount s = n
  pad : blocksPadWord s = 1#64
  aligned : source.toNat % 8 = 0
  read : ∀ i w, i + w ≤ n → s.mem.canRead (source + BitVec.ofNat 64 i) w = true
  scratch : ∀ i < n, 24 ≤ (source + BitVec.ofNat 64 i - aeadAbsorbFloor call.cpu).toNat

theorem AeadInitialized.accumulator {base mode call out m}
    (state : @AeadInitialized base mode call out m) :
    AeadPolyState out.mem (aeadStatePtr call.cpu) (readKeyWords m (aeadWorkspace call.cpu)) 0 := by
  rw [state.state]
  exact AeadPolyState.initialized _ _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14500000 in
theorem aead_absorb_call {base mode} (call : AeadInvocation base mode) {s first source n key acc}
    (prior : AeadReplay mode base call.cpu first s) (label : CallLabel)
    (caller : label.caller ∈ aeadRoutines mode) (callee : label.callee = .absorb)
    (args : AeadBlocksOperands call label s source n)
    (state : AeadPolyState s.mem (aeadStatePtr call.cpu) key acc) :
    ∃ out events, AeadReplay mode base call.cpu (first ++ events) out ∧
      ReturnedCall (aeadRoutines mode) base label s out events ∧
      BlocksEntry (enteredCall base label s) true ∧
      BlocksReplay (routineAddress base .absorb) (enteredCall base label s)
        (blocksPath (blocksInputCount (enteredCall base label s))) events.tail out ∧
      AeadPolyState out.mem (aeadStatePtr call.cpu) key
        (nativeAbsorb (initWord key 3).toNat (initWord key 4).toNat acc
          (messageChunks (messageAt s.mem source n)) true) ∧
      (∀ p, 24 ≤ (p - aeadAbsorbFloor call.cpu).toNat → 24 ≤ (p - aeadStatePtr call.cpu).toNat →
        out.mem.cells p = s.mem.cells p) := by
  let inside := enteredCall base label s
  have active : CallRoutine.absorb ∈ aeadRoutines mode := by simp [aeadRoutines]
  have site := prior.callReady call rfl label caller (callee ▸ active) args.pc
  have get (r : Reg) (other : r ≠ 1#5) : inside.reg r = s.reg r :=
    enteredCall_reg _ _ _ _ other
  have p0 := (get 10#5 (by decide)).trans args.state
  have p1 := (get 11#5 (by decide)).trans args.ptr
  have p2 : blocksInputCount inside = n := by
    rw [blocksInputCount, blocksCountWord, get 12#5 (by decide)]
    exact args.count
  have p3 : blocksPadWord inside = 1#64 := by
    rw [blocksPadWord, get 12#5 (by decide)]
    exact args.pad
  have ctrl : inside.reg 12#5 = aeadWorkspace call.cpu :=
    (get 12#5 (by decide)).trans args.control
  have sp := (get 2#5 (by decide)).trans args.stack
  have memory : inside.mem = s.mem := rfl
  have floor : stackFloor inside = aeadAbsorbFloor call.cpu := by
    rw [stackFloor, sp, aead_workspace, aeadAbsorbFloor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have outsideState (i : Nat) (hi : i < 64) : 24 ≤
      (aeadStatePtr call.cpu + BitVec.ofNat 64 i - aeadAbsorbFloor call.cpu).toNat := by
    rw [aead_state_address, aeadAbsorbFloor]
    change 24 ≤ ((aeadStack call.cpu).base + BitVec.ofNat 64 336 + BitVec.ofNat 64 i -
      ((aeadStack call.cpu).base + BitVec.ofNat 64 240)).toNat
    rw [sub_stack_offset _ 336 i 240 (by omega) (by decide)]
    omega
  have words (i : Nat) (lo : 3 ≤ i) (hi : i < 8) : limb inside i = initWord key i := by
    rw [limb, p0, memory]
    exact state.keyWords i lo hi
  have code := (prior.keeps_code (call.codeGrants _ active) (call.code _ active)).1
  have entry : BlocksEntry inside true := by
    refine ⟨?_, ?_, p3, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi a b collide
      rw [p0, floor, BitVec.add_assoc, ← BitVec.ofNat_add] at collide
      have h := outsideState (8 * i + a.val) (by have := a.isLt; omega)
      rw [collide, BitVec.add_assoc, ← BitVec.ofNat_add, address_delta, BitVec.toNat_ofNat] at h
      have := b.isLt
      omega
    · rw [floor, p1, p2]
      exact args.scratch
    · rw [p0, memory, state.value]
      exact state.bound
    · rw [words 3 (by decide) (by decide)]
      exact clampLow_lt key.low
    · rw [words 4 (by decide) (by decide)]
      exact clampHigh_lt key.high
    · rw [words 4 (by decide) (by decide)]
      exact clampHigh_divisible key.high
    · rw [words 5 (by decide) (by decide), words 4 (by decide) (by decide)]
      exact clampHigh_scaled key.high
  have stackAligned : (stackFloor inside).toNat % 8 = 0 := by
    rw [stackFloor, sp, BitVec.sub_eq_add_neg]
    exact aligned_add (aeadWorkspace call.cpu) (-32#64) (aead_workspace_aligned call) (by decide)
  have stateAligned : (inside.reg 10#5).toNat % 8 = 0 := by
    rw [p0, aeadStatePtr]
    exact aligned_add (aeadWorkspace call.cpu) 64#64 (aead_workspace_aligned call) (by decide)
  have rights : BlocksGrants inside := by
    refine ⟨stackAligned, stateAligned, p1.symm ▸ args.aligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ctrl]
      exact aead_workspace_aligned call
    · rw [memory, ctrl, aead_workspace]
      exact (prior.memory_grants _ _).2 (call.stack_canRead 272 8 (by decide))
    · rw [memory, ctrl, aead_workspace, BitVec.add_assoc]
      exact (prior.memory_grants _ _).2 (call.stack_canRead 280 8 (by decide))
    · intro i w hi
      rw [memory, floor, aeadAbsorbFloor, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (prior.memory_grants _ _).2 (call.stack_canRead (240 + i) w (by omega))
    · intro i w hi
      rw [memory, floor, aeadAbsorbFloor, BitVec.add_assoc, ← BitVec.ofNat_add, (prior.memory_grants _ _).1]
      exact call.stack_canWrite (240 + i) w (by omega)
    · rw [memory, p1, p2]
      exact args.read
    · intro i hi
      rw [memory, p0, aead_state_address, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (prior.memory_grants _ _).2 (call.stack_canRead (336 + 8 * i) 8 (by omega))
    · intro i hi
      rw [memory, p0, aead_state_address, BitVec.add_assoc, ← BitVec.ofNat_add, (prior.memory_grants _ _).1]
      exact call.stack_canWrite (336 + 8 * i) 8 (by omega)
  have codeIn : BlocksCode (routineAddress base .absorb) inside := ⟨code.align, code.executable⟩
  obtain ⟨events, result, effects, body⟩ := blocks_call label s site callee caller active true entry codeIn rights
  have value := effects.exactAccumulator
  rw [words 3 (by decide) (by decide), words 4 (by decide) (by decide), p0, p1, p2, memory, state.value] at value
  conv_lhs at value => rw [← p2]
  have limit := effects.reduced
  rw [p0, value] at limit
  have same p a b := effects.frame p (floor.symm ▸ a) (p0.symm ▸ b)
  have next := state.with_value value limit (fun i lo hi => by
    apply same
    · exact outsideState i hi
    · rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      exact lo)
  exact ⟨_, events, prior.append (.poly result.replay), result, entry, body, next, same⟩

end Crypto.Poly1305.RISCV64
