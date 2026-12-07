import Proofs.Ed25519PublicKey.RISCV64ReboundPointResult

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (savedBase reservedStack caller_return_memory)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.Baseline (BorrowScope)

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

attribute [local irreducible] reboundPointEntry pointMulEntry mulCopied mulReturned mulLoop

private theorem pointReturnedMemory (s : CPU) :
    (mulReturned s).mem = (mulCopied s).mem := by
  unfold mulReturned pointMulReturnCode
  exact caller_return_memory 384 _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem reboundPoint_keepsRootFrame {s expanded : CPU} {seed : Vector UInt8 32} {scope : BorrowScope}
    (v : ReboundPointView s expanded seed) (native : CallerPointMulRun scope s (reboundPointEntry expanded))
    (i : Fin 13) (j : Fin 8) :
    let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
    (mulReturned (reboundPointEntry expanded)).mem.cells p = expanded.mem.cells p := by
  let call := reboundPointEntry expanded
  let entered := pointMulEntry call
  let off := 688 + 8 * i.val + j.val
  let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
  have hi := i.isLt
  have hj := j.isLt
  obtain ⟨_, rounds, snapshot, _, _, _⟩ := native
  have stack := (pointMulEntry_initial call snapshot).stack
  have position : reservedStack call 384 = s.reg 2#5 - 800#64 := by
    rw [show reservedStack call 384 = _ from v.frame]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have offset : p = reservedStack call 384 + BitVec.ofNat 64 off := by
    rw [position]
    exact rootPointSlot _ i j
  have bounds := pointEntryCellBounds p (reservedStack call 384) off
    (by unfold off; omega) (by unfold off; omega) offset
  have apart : 104 ≤ (p - savedBase call).toNat := by
    rw [pointPaddingFromFrame]
    exact bounds.2.2
  have first := pointMulEntry_outside call snapshot p bounds.1 bounds.2.1 apart
  have start : p = entered.reg 2#5 + BitVec.ofNat 64 off :=
    offset.trans (congrArg (· + BitVec.ofNat 64 off) stack.symm)
  have output : call.reg 10#5 = entered.reg 2#5 + 560#64 := by
    rw [show call.reg 10#5 = _ from v.destination, show entered.reg 2#5 = _ from stack, position]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have middle := reboundMulCopied_keepsStackByte call snapshot output rounds off
    (by unfold off; omega) (by unfold off; omega) (Or.inr (by unfold off; omega))
  have changeAddr := congrArg (fun q => (mulCopied call).mem.cells q = entered.mem.cells q) start
  have kept : (mulCopied call).mem.cells p = entered.mem.cells p := Eq.mpr changeAddr middle
  exact (congrArg (fun (mem : Arm64.Memory) => mem.cells p) (pointReturnedMemory call)).trans
    (kept.trans (first.trans (congrArg (fun (mem : Arm64.Memory) => mem.cells p)
      (reboundPointArguments expanded).2.2.2.1)))

end Crypto.Ed25519.PublicKey.RISCV64
