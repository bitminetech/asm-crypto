import Proofs.Ed25519PublicKey.RISCV64CallerPointMul

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (savedBase reservedStack caller_return_memory)
open Crypto.SHA512Block.RISCV64 (wordOffset)

set_option maxRecDepth 8192 in
private theorem pointDispatchMemory (before : CPU) :
    (Crypto.Poly1305.RISCV64.execute publicKeyMultiplyCall before).mem = before.mem := rfl

attribute [local irreducible] publicKeyExpanded in
private theorem pointDispatch_memory (s : CPU) :
    (publicKeyMultiplyEntry s).mem = (publicKeyExpanded s).mem :=
  pointDispatchMemory (publicKeyExpanded s)

set_option maxRecDepth 8192 in
private theorem pointReturn_memory (s : CPU) :
    (publicKeyMultiplied s).mem = (mulCopied (publicKeyMultiplyEntry s)).mem :=
  by
    unfold publicKeyMultiplied mulReturned pointMulReturnCode
    exact caller_return_memory 384 _

private theorem rootPointSlot (sp : Addr) (i : Fin 13) (j : Fin 8) :
    sp - 112#64 + wordOffset i.val + BitVec.ofNat 64 j.val =
      sp - 800#64 + BitVec.ofNat 64 (688 + 8 * i.val + j.val) := by
  unfold wordOffset
  rw [BitVec.ofNat_add, BitVec.ofNat_add]
  have base : sp - 112#64 = sp - 800#64 + BitVec.ofNat 64 688 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [base]
  ac_rfl

private theorem rootPointSlotGap (sp : Addr) (off origin len : Nat) (gap : origin + len ≤ off)
    (bound : off < 2^64) :
    len ≤ (sp + BitVec.ofNat 64 off - (sp + BitVec.ofNat 64 origin)).toNat := by
  have eq : sp + BitVec.ofNat 64 off =
      BitVec.ofNat 64 (off - origin) + (sp + BitVec.ofNat 64 origin) := by
    rw [BitVec.add_comm (BitVec.ofNat 64 (off - origin)), BitVec.add_assoc, ← BitVec.ofNat_add,
      Nat.add_sub_cancel' (by omega : origin ≤ off)]
  rw [eq, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem composePointFrame (p : Addr) (start called entered loopStart copied returned : CPU)
    (call : called.mem = start.mem) (enter : entered.mem.cells p = called.mem.cells p)
    (loopEntry : loopStart = entered) (loop : copied.mem.cells p = loopStart.mem.cells p)
    (ret : returned.mem = copied.mem) : returned.mem.cells p = start.mem.cells p :=
  (congrArg (fun mem => mem.cells p) ret).trans
    (loop.trans ((congrArg (fun cpu : CPU => cpu.mem.cells p) loopEntry).trans
      (enter.trans (congrArg (fun mem => mem.cells p) call))))

private theorem pointPaddingFromFrame (s : CPU) :
    savedBase s = reservedStack s 384 + 384#64 := by
  rw [reservedStack, savedBase, show BitVec.ofNat 64 (384 + 112) = 112#64 + 384#64 from rfl,
    ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem pointEntryCellBounds (p sp : Addr) (off : Nat) (lower : 488 ≤ off) (upper : off < 2^64)
    (atOffset : p = sp + BitVec.ofNat 64 off) :
    128 ≤ (p - sp).toNat ∧ 128 ≤ (p - (sp + 256#64)).toNat ∧ 104 ≤ (p - (sp + 384#64)).toNat := by
  rw [atOffset]
  exact ⟨by simpa using rootPointSlotGap sp off 0 128 (by omega) upper,
    rootPointSlotGap sp off 256 128 (by omega) upper,
    rootPointSlotGap sp off 384 104 (by omega) upper⟩

attribute [local irreducible] publicKeyExpanded publicKeyMultiplied publicKeyMultiplyEntry mulStart pointMulEntry

private theorem changePointCellAddress (after before : CPU) (p q : Addr) (eq : p = q)
    (kept : after.mem.cells q = before.mem.cells q) :
    after.mem.cells p = before.mem.cells p := by rw [eq]; exact kept

set_option maxRecDepth 8192 in
private theorem pointEntry_keepsRootSaveCell (s : CPU)
    (snapshot : SnapshotDisjoint (mulEntryPointers (publicKeyMultiplyEntry s)) 12#5 256)
    (i : Fin 13) (j : Fin 8)
    (address : savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val =
      (mulStart s).reg 2#5 + BitVec.ofNat 64 (688 + 8 * i.val + j.val)) :
    let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
    (pointMulEntry (publicKeyMultiplyEntry s)).mem.cells p = (publicKeyMultiplyEntry s).mem.cells p := by
  let off := 688 + 8 * i.val + j.val
  let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
  have position : p = (mulStart s).reg 2#5 + BitVec.ofNat 64 off := address
  have hi := i.isLt
  have hj := j.isLt
  have stack := (pointMulEntry_initial (publicKeyMultiplyEntry s) snapshot).stack
  have localFrame := (congrArg (fun st : CPU => st.reg 2#5) (mulStart_eq_entry s)).trans stack
  have atFrame : p = reservedStack (publicKeyMultiplyEntry s) 384 + BitVec.ofNat 64 off :=
    position.trans (congrArg (· + BitVec.ofNat 64 off) localFrame)
  have bounds := pointEntryCellBounds p (reservedStack (publicKeyMultiplyEntry s) 384) off
    (by unfold off; omega) (by unfold off; omega) atFrame
  have away : 104 ≤ (p - savedBase (publicKeyMultiplyEntry s)).toNat := by
    rw [pointPaddingFromFrame]
    exact bounds.2.2
  exact pointMulEntry_outside (publicKeyMultiplyEntry s) snapshot p bounds.1 bounds.2.1 away

set_option maxRecDepth 8192 in
theorem callerPointMultiply_keepsRootSaveCells (s : CPU)
    (snapshot : SnapshotDisjoint (mulEntryPointers (publicKeyMultiplyEntry s)) 12#5 256)
    (rounds : ∀ i < 256, PointMulIterationGeometry (mulRound s i))
    (expanded : PointCoreABI (publicKeyExpandEntry s) (publicKeyExpanded s))
    (i : Fin 13) (j : Fin 8) :
    let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
    (publicKeyMultiplied s).mem.cells p = (publicKeyExpanded s).mem.cells p := by
  let off := 688 + 8 * i.val + j.val
  let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
  have hi := i.isLt
  have hj := j.isLt
  have expandedSP := expanded.stack.trans (publicKeyExpand_entryStack s)
  have startSP : (mulStart s).reg 2#5 = s.reg 2#5 - 800#64 := by
    rw [mulStart_stack s snapshot, expandedSP, reservedStack, BitVec.sub_sub]
    rfl
  have address : p = (mulStart s).reg 2#5 + BitVec.ofNat 64 off := by
    rw [startSP]
    exact rootPointSlot _ i j
  have before := mulCopied_keepsStackByte s snapshot rounds off (by unfold off; omega) (by unfold off; omega)
    (Or.inr (by unfold off; omega))
  have entered := pointEntry_keepsRootSaveCell s snapshot i j address
  have middle : (mulCopied (publicKeyMultiplyEntry s)).mem.cells p = (mulStart s).mem.cells p :=
    changePointCellAddress _ _ p _ address before
  exact composePointFrame p (publicKeyExpanded s) (publicKeyMultiplyEntry s) (pointMulEntry (publicKeyMultiplyEntry s))
    (mulStart s) (mulCopied (publicKeyMultiplyEntry s)) (publicKeyMultiplied s)
    (pointDispatch_memory s) entered (mulStart_eq_entry s) middle (pointReturn_memory s)

end Crypto.Ed25519.PublicKey.RISCV64
