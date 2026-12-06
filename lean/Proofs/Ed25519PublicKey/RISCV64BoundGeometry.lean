import Proofs.Ed25519PublicKey.RISCV64PointFrameGeometry
import Proofs.Ed25519PublicKey.RISCV64BasePointPlacement
import Proofs.Ed25519PublicKey.RISCV64BasePointImage
import Proofs.Ed25519PublicKey.RISCV64EncodeStack
import Proofs.Ed25519PublicKey.RISCV64ScheduledLocalResult
import Proofs.Ed25519PublicKey.RISCV64PublicKeySave

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.Poly1305.RISCV64 (reservedStack savedBase)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.Ed25519.PublicKey (basePoint)

attribute [local irreducible] publicKeyExpanded publicKeyMultiplyEntry mulLoop pointMulEntry mulEntryPointers
  publicKeyMultiplied publicKeyEncoded

theorem mulStart_stack (s : CPU)
    (snapshot : SnapshotDisjoint (mulEntryPointers (publicKeyMultiplyEntry s)) 12#5 256) :
    (mulStart s).reg 2#5 = (publicKeyExpanded s).reg 2#5 - 496#64 := by
  have entered := pointMulEntry_initial (publicKeyMultiplyEntry s) snapshot
  change (pointMulEntry (publicKeyMultiplyEntry s)).reg 2#5 = _
  rw [entered.stack, reservedStack, publicKeyMultiply_entryStack]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
def publicKey_mulOperandPlacement (s : CPU)
    (snapshot : SnapshotDisjoint (mulEntryPointers (publicKeyMultiplyEntry s)) 12#5 256)
    (geometry : ∀ i < 256, PointMulIterationGeometry (mulRound s i))
    (baseWord : let ready := mulEntryPointers (publicKeyMultiplyEntry s)
      (pointAt ready (ready.reg 12#5)).point = basePoint)
    (expanded : PointCoreABI (publicKeyExpandEntry s) (publicKeyExpanded s)) :
    MulOperandPlacement s := by
  have expandedSP : (publicKeyExpanded s).reg 2#5 = reservedStack s 192 :=
    expanded.stack.trans (publicKeyExpand_entryStack s)
  have scalar : ∀ j : Fin 32,
      (publicKeyMultiplyEntry s).mem.read8 (scalarByteAddr s j) =
        (publicKeyExpanded s).mem.read8 ((publicKeyExpandEntry s).reg 10#5 + BitVec.ofNat 64 j.val) :=
    publicKeyScalar_argument s expandedSP
  have initialSP := mulStart_stack s snapshot
  have stageSP (n : Nat) (fits : n < 256) : (mulRound s n).reg 2#5 = (mulStart s).reg 2#5 :=
    mulLoop_stack (mulStart s) n (fun i hi => geometry i (by omega))
  refine ⟨snapshot, geometry, baseWord, scalar, publicKeyMultiply_scalarEntry s, ?_, ?_⟩
  · intro i hi j
    have whole := pointMulRound_protectsAbove (mulRound s i) (geometry i hi) (256 + j.val)
      (by omega) (by have := j.isLt; omega)
    simpa only [stageSP i hi, BitVec.ofNat_add, ← BitVec.add_assoc, basePointAddr] using whole
  · intro i hi j
    have whole := pointMulRound_protectsAbove (mulRound s i) (geometry i hi) (496 + j.val)
      (by omega) (by have := j.isLt; omega)
    have addr : (mulRound s i).reg 2#5 + BitVec.ofNat 64 (496 + j.val) = scalarByteAddr s j := by
      rw [stageSP i hi, initialSP, BitVec.ofNat_add, ← BitVec.add_assoc]
      change (publicKeyExpanded s).reg 2#5 - 496#64 + 496#64 + BitVec.ofNat 64 j.val = _
      rw [BitVec.sub_add_cancel, scalarByteAddr, (publicKeyMultiply_callArgs s).2.1]
    rwa [addr] at whole

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem publicKey_mulComputedGeometry (s : CPU)
    (snapshot : SnapshotDisjoint (mulEntryPointers (publicKeyMultiplyEntry s)) 12#5 256)
    (rounds : ∀ i < 256, PointMulIterationGeometry (mulRound s i)) :
    let finish := mulComputed (publicKeyMultiplyEntry s)
    finish.reg 2#5 = (mulStart s).reg 2#5 ∧
      finish.reg 8#5 = (mulStart s).reg 2#5 + BitVec.ofNat 64 560 := by
  let finish := mulComputed (publicKeyMultiplyEntry s)
  have sp : finish.reg 2#5 = (mulStart s).reg 2#5 :=
    mulLoop_stack (mulStart s) 256 rounds
  have dest : finish.reg 8#5 = (mulStart s).reg 2#5 + BitVec.ofNat 64 560 := by
    have keep := mulLoop_keeps (mulStart s) 8#5 (Or.inl rfl) 256 rounds
    have entry := (pointMulEntry_initial (publicKeyMultiplyEntry s) snapshot).destination
    rw [show finish.reg 8#5 = (mulStart s).reg 8#5 from keep,
      show (mulStart s).reg 8#5 = (publicKeyMultiplyEntry s).reg 10#5 from entry,
      (publicKeyMultiply_callArgs s).1, mulStart_stack s snapshot]
    change _ = (publicKeyExpanded s).reg 2#5 - 496#64 + 560#64
    rw [show 560#64 = 496#64 + 64#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  exact ⟨sp, dest⟩

set_option maxRecDepth 8192 in
theorem publicKey_mulOutputDisjoint (s : CPU)
    (snapshot : SnapshotDisjoint (mulEntryPointers (publicKeyMultiplyEntry s)) 12#5 256)
    (rounds : ∀ i < 256, PointMulIterationGeometry (mulRound s i)) :
    PointOutputDisjoint (mulComputed (publicKeyMultiplyEntry s)) := by
  let finish := mulComputed (publicKeyMultiplyEntry s)
  obtain ⟨sp, dest⟩ := publicKey_mulComputedGeometry s snapshot rounds
  refine ⟨?_⟩
  intro i j
  change 128 ≤ (finish.reg 2#5 + wordOffset i.val + BitVec.ofNat 64 j.val - finish.reg 8#5).toNat
  rw [sp, dest, wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact wrappedStackOffset ((mulStart s).reg 2#5) (8 * i.val + j.val) 560 128
    (by have := i.isLt; have := j.isLt; omega) (by decide) (by decide)

private theorem computedFromStart (s : CPU) :
    mulComputed (publicKeyMultiplyEntry s) = mulLoop (mulStart s) 256 := rfl

private theorem copiedFromComputed (s : CPU) :
    mulCopied s = Crypto.Poly1305.RISCV64.execute (pointOutputCode 16) (mulComputed s) := rfl

attribute [local irreducible] mulComputed mulCopied mulStart

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem mulCopied_keepsStackByte (s : CPU)
    (snapshot : SnapshotDisjoint (mulEntryPointers (publicKeyMultiplyEntry s)) 12#5 256)
    (rounds : ∀ i < 256, PointMulIterationGeometry (mulRound s i))
    (off : Nat) (lo : 256 ≤ off) (hi : off ≤ 1024) (outside : off < 560 ∨ 688 ≤ off) :
    let byte := (mulStart s).reg 2#5 + BitVec.ofNat 64 off
    (mulCopied (publicKeyMultiplyEntry s)).mem.cells byte = (mulStart s).mem.cells byte := by
  let byte := (mulStart s).reg 2#5 + BitVec.ofNat 64 off
  let finish := mulComputed (publicKeyMultiplyEntry s)
  have geometry := publicKey_mulComputedGeometry s snapshot rounds
  have gap : 128 ≤ (byte - finish.reg 8#5).toNat := by
    rw [show finish.reg 8#5 = _ from geometry.2]
    rcases outside with before | after
    · exact wrappedStackOffset ((mulStart s).reg 2#5) off 560 128 before (by decide) (by decide)
    · have h : byte = (mulStart s).reg 2#5 + BitVec.ofNat 64 560 + BitVec.ofNat 64 (off - 560) := by
        simp only [byte, BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [Nat.add_sub_cancel' (by omega : 560 ≤ off)]
      rw [h, BitVec.add_comm ((mulStart s).reg 2#5 + BitVec.ofNat 64 560), BitVec.add_sub_cancel,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  have output := pointOutput_effect finish (publicKey_mulOutputDisjoint s snapshot rounds) 16 (by decide)
  change (mulCopied (publicKeyMultiplyEntry s)).mem.cells byte = (mulStart s).mem.cells byte
  rw [copiedFromComputed, show (Crypto.Poly1305.RISCV64.execute (pointOutputCode 16) finish).mem = _ from output.memory,
    writeWords_outside _ _ _ _ _ gap]
  rw [show finish = _ from computedFromStart s]
  exact mulLoop_protectsAbove (mulStart s) 256 off (by omega) (by omega) rounds

theorem mulStart_eq_entry (s : CPU) : mulStart s = pointMulEntry (publicKeyMultiplyEntry s) :=
  (show pointMulEntry (publicKeyMultiplyEntry s) = mulStart s from by unfold mulStart; rfl).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_mulSavedReturn (s : CPU)
    (snapshot : SnapshotDisjoint (mulEntryPointers (publicKeyMultiplyEntry s)) 12#5 256)
    (rounds : ∀ i < 256, PointMulIterationGeometry (mulRound s i))
    (aligned : ((publicKeyMultiplyEntry s).reg 1#5).toNat % 2 = 0) :
    SavedCallerReturn (publicKeyMultiplyEntry s) (mulCopied (publicKeyMultiplyEntry s)) := by
  let call := publicKeyMultiplyEntry s
  have entered := pointMulEntry_initial call snapshot
  have saved : savedBase call = (mulStart s).reg 2#5 + BitVec.ofNat 64 384 := by
    rw [mulStart_eq_entry, show (pointMulEntry call).reg 2#5 = _ from entered.stack,
      reservedStack, savedBase, show BitVec.ofNat 64 (384 + 112) = 112#64 + BitVec.ofNat 64 384 from rfl,
      ← BitVec.sub_sub, BitVec.sub_add_cancel]
  refine ⟨aligned, ?_⟩
  intro i
  let word := savedBase call + BitVec.ofNat 64 (8 * i.val)
  have kept : (mulCopied call).mem.read64 word = (mulStart s).mem.read64 word := by
    apply read64_eq_of_cells
    intro j
    let off := 384 + 8 * i.val + j.val
    have lo : 384 ≤ off := by unfold off; omega
    have hi : off < 488 := by unfold off; have := i.isLt; have := j.isLt; omega
    have position : word + BitVec.ofNat 64 j.val = (mulStart s).reg 2#5 + BitVec.ofNat 64 off := by
      simp only [word, saved, off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    rw [position]
    exact mulCopied_keepsStackByte s snapshot rounds off (by omega) (by omega) (Or.inl (by omega))
  rw [mulStart_eq_entry] at kept
  exact kept.trans (pointMulEntry_savedWord call snapshot i)

private theorem encodeCall_stack (s : CPU) :
    (Crypto.Poly1305.RISCV64.execute publicKeyEncodeCall s).reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [Crypto.Poly1305.RISCV64.execute, publicKeyEncodeCall,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.reg, CPU.put, CPU.advance]

private theorem encodeEntry_stack (s : CPU) :
    (publicKeyEncodeEntry s).reg 2#5 = (publicKeyMultiplied s).reg 2#5 :=
  encodeCall_stack (publicKeyMultiplied s)

private theorem publicKeyEncoded_eq (s : CPU) :
    publicKeyEncoded s = Crypto.Poly1305.RISCV64.execute (Crypto.Poly1305.RISCV64.callerLeave 96)
      (encodeStored (publicKeyEncodeEntry s)) := by
  unfold publicKeyEncoded encodeReturned encodeReturnCode
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_scheduledResultFromOperands (s : CPU) (seed : Vector UInt8 32)
    (place : PublicKeyPlacement s)
    (expand : ExpandInvocation (publicKeyExpandEntry s) seed)
    (roundCalls : ∀ i < 256, PointMulIterationCalls (mulRound s i))
    (loadedBase : BasePointLoaded s (s.pc + 6448#64))
    (encoder : EncodeReferencePlacement (publicKeyEncodeEntry s))
    (hashStack : (expandAfterHash (publicKeyExpandEntry s)).reg 2#5 = reservedStack (publicKeyExpandEntry s) 64)
    (expandFrame : SavedCallerReturn (publicKeyExpandEntry s) (expandReadyReturn (publicKeyExpandEntry s)))
    (linkAligned : (s.reg 1#5).toNat % 2 = 0)
    (preserved : ∀ i : Fin 13, let addr := savedBase s + BitVec.ofNat 64 (8 * i.val)
      (publicKeyEncoded s).mem.read64 addr = (publicKeySaved s).mem.read64 addr)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (env : MemorySchedule (publicKeyScope s).protected)
    (m : Machine) (board : ScalarBoard m) (start : StateAgrees m s) :
    ∃ events next out, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env 0 m s events next out ∧
      StateAgrees next out ∧ SystemRegistersAgree m next ∧ ScheduledPublicKeyResult s out seed := by
  have expanded : PointCoreABI (publicKeyExpandEntry s) (publicKeyExpanded s) := by
    unfold publicKeyExpanded
    exact expandReturned_abi (publicKeyExpandEntry s) hashStack expandFrame
  have snapshot := publicKey_snapshotPlacement s expanded geometry
  have lower : 800 ≤ (s.reg 2#5).toNat := by
    have available : 1664 ≤ (s.reg 2#5).toNat := geometry.available
    omega
  have expandedSP : (publicKeyExpanded s).reg 2#5 = reservedStack s 192 :=
    expanded.stack.trans (publicKeyExpand_entryStack s)
  have startSP : (mulStart s).reg 2#5 = s.reg 2#5 - BitVec.ofNat 64 800 := by
    rw [mulStart_stack s snapshot, expandedSP, reservedStack, BitVec.sub_sub]
    rfl
  have noWrap : ((mulStart s).reg 2#5).toNat + 128 < 2^64 := by
    rw [startSP]
    have extent := Crypto.HMACSHA256.frame_base_end (s.reg 2#5) 800 lower
    have limit := (s.reg 2#5).isLt
    omega
  have index : (mulStart s).reg 18#5 = 255#64 := by
    rw [mulStart_eq_entry]
    exact (pointMulEntry_initial (publicKeyMultiplyEntry s) snapshot).index
  have rounds := pointMulLoopGeometry (mulStart s) index noWrap roundCalls
  have baseWord := publicKey_basePointPlacement s seed place expand expanded geometry rights
    (basePointLoaded_words s _ loadedBase)
  have output := publicKey_mulOutputDisjoint s snapshot rounds
  have alignedCall : ((publicKeyMultiplyEntry s).reg 1#5).toNat % 2 = 0 := by
    rw [publicKey_multiplyLink s expanded.returns, BitVec.toNat_add]
    change (s.pc.toNat + 54) % 2^64 % 2 = 0
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have entryAligned := place.save.executable.align
    omega
  have mulFrame := publicKey_mulSavedReturn s snapshot rounds alignedCall
  have multiplied : PointCoreABI (publicKeyMultiplyEntry s) (publicKeyMultiplied s) := by
    unfold publicKeyMultiplied
    refine pointMulReturned_abi (publicKeyMultiplyEntry s) snapshot ?_ output mulFrame
    intro i hi
    rw [← mulStart_eq_entry s]
    exact rounds i hi
  have placement := publicKey_mulOperandPlacement s snapshot rounds baseWord expanded
  have inputs := boundOperands_readPlacement s seed expand placement output encoder expanded multiplied
  have encodeStack := encodeStored_stack (publicKeyEncodeEntry s) encoder
  have encoderReturnStack : (publicKeyEncoded s).reg 2#5 = (publicKeyEncodeEntry s).reg 2#5 := by
    rw [publicKeyEncoded_eq, Crypto.Poly1305.RISCV64.caller_return_stack, encodeStack, reservedStack, BitVec.sub_add_cancel]
  have stack : (publicKeyEncoded s).reg 2#5 = reservedStack s 192 :=
    encoderReturnStack.trans ((encodeEntry_stack s).trans (multiplied.stack.trans
      ((publicKeyMultiply_entryStack s).trans expandedSP)))
  have frame := publicKeyFrameAtReturn_of_preservation s stack linkAligned preserved
  exact publicKey_scheduledLocalResult s seed place inputs frame geometry rights env m board start

end Crypto.Ed25519.PublicKey.RISCV64
