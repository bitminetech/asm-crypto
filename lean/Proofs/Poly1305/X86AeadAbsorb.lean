import Proofs.Poly1305.X86AeadInit
import Proofs.Poly1305.X86BlocksEqual
import Proofs.Poly1305.AeadState

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (address_delta bv_add_sub_add_left write64_cells_outside)
open Crypto.X86_64 (Event byteView byteView_read byteView_read64 byteView_write64)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ChaCha20.X86_64 (execute)

def aeadAbsorbFloor (s : Cpu) : Word := (aeadStack s).base + 56#64

theorem aead_state_address (s : Cpu) : aeadStatePtr s = (aeadStack s).base + 200#64 := by
  rw [aeadStatePtr, aead_workspace, BitVec.add_assoc]
  rfl

theorem sub_stack_offset (base : Word) (i j off : Nat) (fits : i + j < 2 ^ 64)
    (known : off < 2 ^ 64) :
    (base + BitVec.ofNat 64 i + BitVec.ofNat 64 j - (base + BitVec.ofNat 64 off)).toNat =
      (2 ^ 64 - off + (i + j)) % 2 ^ 64 := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv_add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt known, Nat.mod_eq_of_lt fits]

structure AeadBlocksOperands {base mode} (call : AeadInvocation base mode) (label : CallLabel) (s : Cpu)
    (source : Word) (n : Nat) : Prop where
  pc : s.rip = callPC base label
  live : s.ms = none
  stack : s.regs.get .rsp = aeadWorkspace call.cpu
  state : s.regs.get .rdi = aeadStatePtr call.cpu
  ptr : s.regs.get .rsi = source
  control : s.regs.get .rdx = aeadWorkspace call.cpu
  count : inputCount s = n
  pad : blocksPadWord s = 1#64
  read : ∀ i < n, Readable call.authority (source + BitVec.ofNat 64 i)
  scratch : ∀ i < n, 80 ≤ (source + BitVec.ofNat 64 i - aeadAbsorbFloor call.cpu).toNat

theorem AeadInitialized.accumulator {base mode call out m}
    (state : @AeadInitialized base mode call out m) :
    AeadPolyState (byteView out.mem) (aeadStatePtr call.cpu) (readKeyWords m (aeadWorkspace call.cpu)) 0 := by
  rw [state.state]
  exact AeadPolyState.initialized _ _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 17000000 in
theorem aead_absorb_call {base mode} (call : AeadInvocation base mode) {s first source n key acc}
    (prior : AeadReplay mode base call.authority call.cpu first s) (label : CallLabel)
    (caller : label.caller ∈ aeadRoutines mode) (callee : label.callee = .absorb)
    (args : AeadBlocksOperands call label s source n)
    (state : AeadPolyState (byteView s.mem) (aeadStatePtr call.cpu) key acc) :
    ∃ out events, AeadReplay mode base call.authority call.cpu (first ++ events) out ∧
      ReturnedCall (aeadRoutines mode) base label call.authority s out events ∧
      BlocksReplay (routineAddress base .absorb) call.authority (enteredCall base label s)
        (blocksPath (inputCount (enteredCall base label s))) events.tail out ∧
      AeadPolyState (byteView out.mem) (aeadStatePtr call.cpu) key
        (nativeAbsorb (initWord key 3).toNat (initWord key 4).toNat acc
          (messageChunks (messageAt (byteView s.mem) source n)) true) ∧
      (∀ p, 80 ≤ (p - aeadAbsorbFloor call.cpu).toNat → 24 ≤ (p - aeadStatePtr call.cpu).toNat →
        out.mem.read p = s.mem.read p) ∧
      AbsorbCallTrace base label (aeadWorkspace call.cpu) (aeadStatePtr call.cpu) source n events := by
  let inside := enteredCall base label s
  have active : CallRoutine.absorb ∈ aeadRoutines mode := by simp [aeadRoutines]
  have site := prior.callReady call rfl label caller (callee ▸ active) args.pc args.live args.stack
  have get (r : GPR) (k : r ≠ .rsp) : inside.regs.get r = s.regs.get r := enteredCall_reg _ _ _ _ k
  have p0 := (get .rdi (by decide)).trans args.state
  have p1 := (get .rsi (by decide)).trans args.ptr
  have ctrl := (get .rdx (by decide)).trans args.control
  have sp : inside.regs.get .rsp = (aeadStack call.cpu).base + 128#64 := by
    change (enteredCall base label s).regs.get .rsp = _
    rw [enteredCall, Regs.get_set_same, args.stack, aead_workspace, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have floor : stackFloor inside = aeadAbsorbFloor call.cpu := by
    rw [stackFloor, sp, aeadAbsorbFloor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have linker : inside.regs.get .rsp = aeadAbsorbFloor call.cpu + 72#64 := by
    rw [sp, aeadAbsorbFloor, BitVec.add_assoc]
    rfl
  have keep (p : Word) (apart : 80 ≤ (p - aeadAbsorbFloor call.cpu).toNat) :
      (byteView inside.mem).cells p = (byteView s.mem).cells p := by
    change (byteView (s.mem.writeSize .q (s.regs.get .rsp - 8#64) (resume base label))).cells p = _
    rw [byteView_write64, write64_cells_outside]
    change 8 ≤ (p - inside.regs.get .rsp).toNat
    rw [linker, copy_offset_distance _ _ 72 (by omega)]
    omega
  have ctrlAway (i : Nat) (hi : i < 16) :
      80 ≤ (inside.regs.get .rdx + BitVec.ofNat 64 i - aeadAbsorbFloor call.cpu).toNat := by
    rw [ctrl, aead_workspace, aeadAbsorbFloor, sub_stack_offset _ 136 i 56 (by omega) (by decide)]
    omega
  have controlByte (i : Nat) (hi : i < 16) :
      (byteView inside.mem).cells (inside.regs.get .rdx + BitVec.ofNat 64 i) =
        (byteView s.mem).cells (s.regs.get .rdx + BitVec.ofNat 64 i) := by
    rw [← get .rdx (by decide)]
    exact keep _ (ctrlAway i hi)
  have cl : blocksCountWord inside = blocksCountWord s := by
    simp only [blocksCountWord, byteView_read64]
    rw [← get .rdx (by decide)]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    simpa only [get .rdx (by decide)] using controlByte i.val (by have := i.isLt; omega)
  have p2 : inputCount inside = n := (congrArg BitVec.toNat cl).trans args.count
  have p3 : blocksPadWord inside = 1#64 := by
    rw [← args.pad]
    simp only [blocksPadWord, byteView_read64]
    rw [← get .rdx (by decide)]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    simpa only [get .rdx (by decide)] using controlByte (8 + i.val) (by have := i.isLt; omega)
  have outsideState (i : Nat) (hi : i < 64) : 80 ≤
      (aeadStatePtr call.cpu + BitVec.ofNat 64 i - aeadAbsorbFloor call.cpu).toNat := by
    rw [aead_state_address, aeadAbsorbFloor]
    have eq := sub_stack_offset (aeadStack call.cpu).base 200 i 56 (by omega) (by decide)
    change ( (aeadStack call.cpu).base + BitVec.ofNat 64 200 + BitVec.ofNat 64 i -
      ((aeadStack call.cpu).base + BitVec.ofNat 64 56)).toNat = _ at eq
    rw [eq]
    omega
  have inputState := state.preserved (fun i hi => keep _ (outsideState i hi))
  have words (i : Nat) (lo : 3 ≤ i) (hi : i < 8) : limb inside i = initWord key i := by
    rw [limb, byteView_read64, p0]
    exact inputState.keyWords i lo hi
  have input : messageAt (byteView inside.mem) source n = messageAt (byteView s.mem) source n := by
    apply messageAt_congr
    intro i hi
    exact Crypto.ARM64.Imported.read8_of_cell _ (keep _ (args.scratch i hi))
  have code := call.codeGrants _ active
  have codeSize : Crypto.Keccak256.byteLength (routineInstructions .absorb) = blocksSize := by decide +kernel
  have entry : BlocksEntry inside true := by
    refine ⟨args.live, ?_, ?_, ?_, ?_, ?_, ?_, p3, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      change canonical (routineAddress base label.callee + BitVec.ofNat 64 i) = true
      rw [callee]
      exact (code.code i (codeSize ▸ hi)).1
    · rw [enteredCall_return]
      exact site.canonicalResume
    · rw [floor, p0]
      exact fun i hi => (by decide : 72 ≤ 80).trans (outsideState i hi)
    · rw [floor, p1, p2]
      exact fun i hi => (by decide : 72 ≤ 80).trans (args.scratch i hi)
    · intro i hi
      rw [savedBase_offset, floor, p0, aeadAbsorbFloor, aead_state_address, BitVec.add_assoc (aeadStack call.cpu).base 56#64 24#64]
      change 24 ≤ ((aeadStack call.cpu).base + 80#64 + BitVec.ofNat 64 i - ((aeadStack call.cpu).base + 200#64)).toNat
      rw [sub_stack_offset (aeadStack call.cpu).base 80 i 200 (by omega) (by decide)]
      omega
    · rw [floor]
      exact fun i hi => (by decide : 72 ≤ 80).trans (ctrlAway i hi)
    · rw [p0, inputState.value]
      exact inputState.bound
    · rw [words 3 (by decide) (by decide)]
      exact clampLow_lt key.low
    · rw [words 4 (by decide) (by decide)]
      exact clampHigh_lt key.high
    · rw [words 4 (by decide) (by decide)]
      exact clampHigh_divisible key.high
    · rw [words 5 (by decide) (by decide), words 4 (by decide) (by decide)]
      exact clampHigh_scaled key.high
  have grant : BlocksAuthority call.authority inside := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [floor, aeadAbsorbFloor, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_read (56 + i) (by omega)
    · intro i hi
      rw [floor, aeadAbsorbFloor, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_write (56 + i) (by omega)
    · intro i hi
      rw [ctrl, aead_workspace, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_read (136 + i) (by omega)
    · rw [p1, p2]
      exact args.read
    · intro i hi
      rw [p0, aead_state_address, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_read (200 + i) (by omega)
    · intro i hi
      rw [p0, aead_state_address, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_write (200 + i) (by omega)
  obtain ⟨events, result, effects, body⟩ := blocks_call label s site callee caller active true entry code grant
  have value := effects.exactAccumulator
  rw [words 3 (by decide) (by decide), words 4 (by decide) (by decide), p0, p1, p2, inputState.value, input] at value
  conv_lhs at value => rw [← p2]
  have limit := effects.reduced
  rw [p0, value] at limit
  have next := inputState.with_value value limit (fun i lo hi => by
    have scratch : 72 ≤ (aeadStatePtr call.cpu + BitVec.ofNat 64 i - stackFloor inside).toNat := by
      rw [floor]
      exact (by decide : 72 ≤ 80).trans (outsideState i hi)
    have dest : 24 ≤ (aeadStatePtr call.cpu + BitVec.ofNat 64 i - inside.regs.get .rdi).toNat := by
      rw [p0, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      exact lo
    exact congrArg (fun x => some (none, x)) (effects.frame _ scratch dest))
  have head : events = callerObservation label (callPC base label) (aeadWorkspace call.cpu) ++ events.tail := by
    rw (occs := .pos [1]) [result.observation]
    rw [callTrace, callerObservation, args.pc, args.stack]
    rfl
  have bodyPC : inside.rip = routineAddress base .absorb := by
    change routineAddress base label.callee = _
    rw [callee]
  have bodySP : inside.regs.get .rsp = aeadWorkspace call.cpu - 8#64 := by
    change (enteredCall base label s).regs.get .rsp = _
    rw [enteredCall, Regs.get_set_same, args.stack]
  refine ⟨_, events, prior.append (.poly result.replay), result, body, next, ?_,
    ⟨call.authority, inside, _, body, head, entry, bodyPC, bodySP, p0, p1, ctrl, p2⟩⟩
  intro p a b
  apply (effects.frame p (by rw [floor]; omega) (by rw [p0]; exact b)).trans
  simpa only [byteView_read] using Crypto.ARM64.Imported.read8_of_cell p (keep p a)

end Crypto.Poly1305.X86_64
