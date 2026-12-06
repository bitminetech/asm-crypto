import Proofs.Ed25519PublicKey.RISCV64PublicKeySail
import Proofs.Ed25519PublicKey.RISCV64PointMulABI
import Proofs.Ed25519PublicKey.RISCV64EncodeReference

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg reg_advance reg_put reg_zero)
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey (reference basePoint pruneScalar)
open Crypto.Reference.SHA512Block (hashSeed)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots frameSlot frameSlot_index)

private theorem execute_cons (head : Op) (tail : List Op) (s : CPU) :
    execute (head :: tail) s = execute tail (head.step s) := rfl

private theorem execute_nil (s : CPU) : execute [] s = s := rfl

private def statusZeroOp : Op := scalar (.addi 10 0 0#64) 2

private theorem return_seq (s : CPU) :
    execute publicKeyReturnCode s = execute (callerLeave 192) (statusZeroOp.step s) :=
  execute_cons statusZeroOp (callerLeave 192) s

private theorem status_mem (s : CPU) : (statusZeroOp.step s).mem = s.mem := rfl

private theorem status_zero (s : CPU) : (statusZeroOp.step s).reg 10#5 = 0#64 := by
  change (s.put 10#5 (s.reg 0#5 + 0#64) |>.advance 2).reg 10#5 = _
  rw [reg_advance, reg_put, if_neg (by decide : (10#5 : Reg) ≠ 0), if_pos rfl, BitVec.add_zero]
  exact reg_zero s

attribute [local irreducible] execute mulLoop expandReturned mulReturned encodeReturned
  pointMulEntry mulComputed mulDoubled mulAdded mulEntryPointers

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
structure PublicKeyReferencePlacement (s : CPU) (seed : Vector UInt8 32) where
  expand : ExpandInvocation (publicKeyExpandEntry s) seed
  multiplySnapshot : SnapshotDisjoint (mulEntryPointers (publicKeyMultiplyEntry s)) 12#5 256
  multiplyRound : ∀ i < 256, PointMulIterationGeometry (mulLoop (pointMulEntry (publicKeyMultiplyEntry s)) i)
  baseRead : ∀ i < 256,
    let t := mulLoop (pointMulEntry (publicKeyMultiplyEntry s)) i
    (pointAt (mulDoubled t) (t.reg 2#5 + 256#64)).point = basePoint
  exponentIndex : ∀ i < 256,
    (mulAdded (mulLoop (pointMulEntry (publicKeyMultiplyEntry s)) i)).reg 18#5 = BitVec.ofNat 64 (255 - i)
  scalarRead : ∀ (i : Fin 256) (j : Fin 32),
    let t := mulAdded (mulLoop (pointMulEntry (publicKeyMultiplyEntry s)) i.val)
    t.mem.read8 (t.reg 9#5 + BitVec.ofNat 64 j.val) =
      (publicKeyExpanded s).mem.read8 ((publicKeyExpandEntry s).reg 10#5 + BitVec.ofNat 64 j.val)
  multiplyOutput : PointOutputDisjoint (mulComputed (publicKeyMultiplyEntry s))
  encode : EncodeReferencePlacement (publicKeyEncodeEntry s)
  pointRead : encodingPoint (publicKeyEncodeEntry s) =
    pointAt (publicKeyMultiplied s) ((publicKeyMultiplyEntry s).reg 10#5)
  destination : (publicKeyEncodeEntry s).reg 10#5 = s.reg 11#5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem multipliedPoint (s : CPU) (seed : Vector UInt8 32) (inv : PublicKeyReferencePlacement s seed) :
    (pointAt (publicKeyMultiplied s) ((publicKeyMultiplyEntry s).reg 10#5)).point =
      Crypto.Ed25519.PublicKey.scalarMul basePoint 256 (pruneScalar (hashSeed seed)) := by
  let start := pointMulEntry (publicKeyMultiplyEntry s)
  let key := pruneScalar (hashSeed seed)
  have neutral := (pointMulEntry_initial (publicKeyMultiplyEntry s) inv.multiplySnapshot).neutralPoint
  have readByte (i : Nat) (bound : i < 256) :
      let t := mulAdded (mulLoop start i)
      t.mem.read8 (t.reg 9#5 + BitVec.ofNat 64 ((255 - i) / 8)) = scalarByte key ((255 - i) / 8) := by
    let j : Fin 32 := ⟨(255 - i) / 8, by omega⟩
    exact (inv.scalarRead ⟨i, bound⟩ j).trans
      ((expandReturned_scalar (publicKeyExpandEntry s) seed inv.expand j).trans (scalarByte_pruned (hashSeed seed) j))
  let ready : PointMulReferenceInput start basePoint key :=
    ⟨neutral, inv.multiplyRound, inv.baseRead, inv.exponentIndex, readByte⟩
  exact pointMulReturned_point (publicKeyMultiplyEntry s) basePoint key inv.multiplySnapshot ready inv.multiplyOutput

private theorem publicKeyReturned_memory (s : CPU) : (publicKeyReturned s).mem = (publicKeyEncoded s).mem := by
  let zeroed := statusZeroOp.step (publicKeyEncoded s)
  have sequence : publicKeyReturned s = execute (callerLeave 192) zeroed := return_seq (publicKeyEncoded s)
  rw [sequence, caller_return_memory]
  exact status_mem (publicKeyEncoded s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem publicKeyReturned_reference (s : CPU) (seed : Vector UInt8 32) (inv : PublicKeyReferencePlacement s seed) :
    fieldAt (publicKeyReturned s) (s.reg 11#5) = reference seed := by
  have proof := encodeReturned_reference (publicKeyEncodeEntry s) inv.encode
  change fieldAt (publicKeyEncoded s) ((publicKeyEncodeEntry s).reg 10#5) = _ at proof
  rw [inv.destination, inv.pointRead, multipliedPoint s seed inv] at proof
  have same := fieldAt_agrees (publicKeyEncoded s) (publicKeyReturned s) (s.reg 11#5)
    (fun j => congrArg (fun m : Arm64.Memory => m.cells (s.reg 11#5 + BitVec.ofNat 64 j.val))
      (publicKeyReturned_memory s))
  exact same.trans proof

private theorem execute_keeps (s : CPU) (r : Reg) (code : List Op) (keep : code.all (fun op => decide (op.target ≠ some r)) = true) :
    (execute code s).reg r = s.reg r := by
  induction code generalizing s with
  | nil => rw [execute_nil]
  | cons head tail ih =>
    rw [execute_cons]
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at keep
    exact (ih (head.step s) keep.2).trans (head.keeps_register s r keep.1)

set_option maxRecDepth 8192 in
theorem publicKeyReturned_status (s : CPU) : (publicKeyReturned s).reg 10#5 = 0#64 := by
  let zeroed := statusZeroOp.step (publicKeyEncoded s)
  have sequence : publicKeyReturned s = execute (callerLeave 192) zeroed := return_seq (publicKeyEncoded s)
  rw [sequence, execute_keeps zeroed 10#5 (callerLeave 192) (by decide +kernel)]
  exact status_zero (publicKeyEncoded s)


structure PublicKeyFrameAtReturn (s : CPU) : Prop where
  stack : (publicKeyEncoded s).reg 2#5 = reservedStack s 192
  linkAligned : (s.reg 1#5).toNat % 2 = 0
  saved : ∀ i : Fin 13, (publicKeyEncoded s).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
    s.reg (frameSlot i.val).register

private theorem status_stack (s : CPU) : (statusZeroOp.step s).reg 2#5 = s.reg 2#5 := by
  change (s.put 10#5 (s.reg 0#5 + 0#64) |>.advance 2).reg 2#5 = _
  rw [reg_advance, reg_put, if_neg (by decide : (2#5 : Reg) ≠ 0), if_neg (by decide : (2#5 : Reg) ≠ 10#5)]

private theorem publicKeySavedTop (s : CPU) : reservedStack s 192 + 192#64 = savedBase s := by
  unfold reservedStack savedBase
  change s.reg 2#5 - (112#64 + 192#64) + 192#64 = _
  rw [← BitVec.sub_sub, BitVec.sub_add_cancel]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem publicKeyReturned_abi (s : CPU) (frame : PublicKeyFrameAtReturn s) :
    PointCoreABI s (publicKeyReturned s) := by
  let before := statusZeroOp.step (publicKeyEncoded s)
  have sequence : publicKeyReturned s = execute (callerLeave 192) before := return_seq (publicKeyEncoded s)
  have sp : before.reg 2#5 = reservedStack s 192 := (status_stack (publicKeyEncoded s)).trans frame.stack
  have memory : before.mem = (publicKeyEncoded s).mem := status_mem (publicKeyEncoded s)
  rw [sequence]
  refine ⟨?_, ?_, ?_⟩
  · rw [caller_return_stack, sp, reservedStack, BitVec.sub_add_cancel]
  · have link : before.mem.read64 (savedBase s) = s.reg 1#5 := by
      rw [memory]
      simpa using frame.saved ⟨0, by decide⟩
    rw [caller_return_pc, sp, show BitVec.ofNat 64 192 = 192#64 from rfl, publicKeySavedTop, link]
    exact align_link _ frame.linkAligned
  · intro i
    have all : frameSlots = (List.range 13).map frameSlot := by decide +kernel
    have member : frameSlot i.val ∈ frameSlots := by
      rw [all]
      exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
    rw [caller_return_slot 192 before _ member, frameSlotAddress, savedOffset, frameSlot_index i,
      BitVec.ofNat_add, ← BitVec.add_assoc, sp, show BitVec.ofNat 64 192 = 192#64 from rfl, publicKeySavedTop, memory]
    exact frame.saved i

end Crypto.Ed25519.PublicKey.RISCV64
