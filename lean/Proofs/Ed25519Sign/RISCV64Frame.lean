import Proofs.Ed25519Sign.RISCV64Sail
import Proofs.Poly1305.RISCV64MacStart
import Proofs.Poly1305.RISCV64MacFinish

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction reg_put reg_advance reg_write memory_put memory_advance)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (wideFrameOp frameOp FrameDataEqual wideEnter wideLeave wideEnter_effect wideLeave_effect)
open Crypto.HMACSHA256.RISCV64 (frameSlots FrameSlot frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Keccak256 (byteLength)

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

private theorem dataTrans {a b c : CPU} (left : FrameDataEqual a b) (right : FrameDataEqual b c) :
    FrameDataEqual a c :=
  ⟨left.1.trans right.1, left.2.trans right.2⟩

private theorem dataSymm {a b : CPU} (h : FrameDataEqual a b) : FrameDataEqual b a :=
  ⟨h.1.symm, h.2.symm⟩

private theorem applySame {s t : CPU} (same : FrameDataEqual s t) (op : Op)
    (scope : frameOp op = true) : FrameDataEqual (op.step s) (op.step t) :=
  dataTrans (dataSymm (FrameDataEqual.step (s := s) (t := s) ⟨rfl, rfl⟩ op scope))
    (same.step op scope)

private theorem selectedFrame (ops : List Op) (start : Nat) (widen : Nat → Bool) (s t : CPU)
    (same : FrameDataEqual s t) (scope : ops.all frameOp = true) :
    FrameDataEqual
      (execute ((ops.zipIdx start).map fun (op, index) => if widen index then wideFrameOp op else op) s)
      (execute ops t) := by
  induction ops generalizing start s t with
  | nil => exact same
  | cons op ops ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.all_cons, Bool.and_eq_true, execute] at scope ⊢
    split
    · exact ih _ _ _ (same.step op scope.1) scope.2
    · exact ih _ _ _ (applySame same op scope.1) scope.2

def entered (s : CPU) := execute save s

def returned (s : CPU) := execute restore s

theorem entered_effect (s : CPU) :
    (entered s).regs = (s.put 2#5 (s.reg 2#5 - 592#64)).regs ∧
      (entered s).mem = writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13 := by
  have rel : FrameDataEqual (entered s) (execute (callerEnter 480) s) :=
    selectedFrame (callerEnter 480) 0 (fun i => decide (i = 0 ∨ 5 ≤ i)) s s ⟨rfl, rfl⟩ (by decide +kernel)
  have known := caller_enter_execution s 480
  exact ⟨rel.1.trans known.1, rel.2.trans known.2.2⟩

private theorem return_link (s : CPU) (code : List Op) (h : ∃ front, code = front ++ [scalar .ret 2]) :
    (execute code s).pc = (execute code s).reg 1#5 &&& ~~~(1#64) := by
  obtain ⟨front, rfl⟩ := h
  rw [execute_append]
  rfl

set_option maxRecDepth 16000 in
theorem returned_effect (s : CPU) :
    (returned s).reg 2#5 = s.reg 2#5 + 592#64 ∧
      (returned s).pc = s.mem.read64 (s.reg 2#5 + 480#64) &&& ~~~(1#64) ∧
      (returned s).mem = s.mem ∧
      (∀ slot ∈ frameSlots, (returned s).reg slot.register = s.mem.read64 (frameSlotAddress 480 s slot)) := by
  let narrow := execute (callerLeave 480) s
  have rel : FrameDataEqual (returned s) narrow :=
    selectedFrame (callerLeave 480) 0 (fun i => decide (4 ≤ i)) s s ⟨rfl, rfl⟩ (by decide +kernel)
  have reg (r) : (returned s).reg r = narrow.reg r := by simp [CPU.reg, rel.1]
  have ret : ∃ front, restore = front ++ [scalar .ret 2] :=
    ⟨restore.take 14, by decide +kernel⟩
  have thin : ∃ front, callerLeave 480 = front ++ [scalar .ret 2] :=
    ⟨(callerLeave 480).take 14, by decide +kernel⟩
  have pc := (return_link s _ ret).trans ((congrArg (· &&& ~~~(1#64)) (reg 1#5)).trans
    ((return_link s _ thin).symm.trans (caller_return_pc 480 s)))
  have mem : narrow.mem = s.mem := by
    change (execute (callerLeave 480) s).mem = _
    rw [caller_leave_execution]
    exact reloaded_memory 480 s
  exact ⟨(reg _).trans (caller_return_stack 480 s), pc, rel.2.trans mem,
    fun slot present => (reg _).trans (caller_return_slot 480 s slot present)⟩

theorem entered_pc (s : CPU) : (entered s).pc = s.pc + 48#64 := by
  change (execute save s).pc = _
  simp (config := {decide := true}) [save, callerEnter, frameSlots, frameSlot, execute,
    wideFrameOp, scalar, Crypto.SHA512Block.RISCV64.scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.put, CPU.advance, CPU.write,
    BitVec.add_assoc]

private theorem frameDataHead {s t : CPU} (same : FrameDataEqual s t)
    (op : Op) (kind : frameOp op = true) (wide : Bool) :
    (((if wide then wideFrameOp op else op).accesses s).drop 1) = (op.accesses t).drop 1 := by
  have reg (r) : s.reg r = t.reg r := by simp [CPU.reg, same.1]
  cases op with
  | core chacha =>
    cases chacha with
    | core hmac =>
      cases hmac with
      | scalar i =>
        obtain ⟨op, width⟩ := i
        cases op <;> simp only [frameOp, Bool.false_eq_true] at kind
        all_goals cases wide <;>
          simp [wideFrameOp, Crypto.SHA512Block.RISCV64.scalar, Op.accesses,
            Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
            Crypto.RISCV64.Op.accesses, reg]
      | sub | lui | jal => cases kind
    | addImmediateWord => cases kind
  | mul | sltu => cases kind

private theorem selectedData (ops : List Op) (start : Nat) (widen : Nat → Bool) (s t : CPU)
    (same : FrameDataEqual s t) (scope : ops.all frameOp = true) :
    dataEvents ((ops.zipIdx start).map fun (op, index) => if widen index then wideFrameOp op else op) s =
      dataEvents ops t := by
  induction ops generalizing start s t with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.all_cons, Bool.and_eq_true, dataEvents] at scope ⊢
    rw [frameDataHead same op scope.1]
    congr 1
    split
    · exact ih _ _ _ (same.step op scope.1) scope.2
    · exact ih _ _ _ (applySame same op scope.1) scope.2

theorem save_data (s : CPU) : dataEvents save s =
    frameSlots.map (fun slot => .write (savedBase s + BitVec.ofNat 64 (8 * slot.index)) .double) := by
  have widths : dataEvents save s = dataEvents (callerEnter 480) s :=
    selectedData (callerEnter 480) 0 (fun i => decide (i = 0 ∨ 5 ≤ i)) s s ⟨rfl, rfl⟩ (by decide +kernel)
  rw [widths, caller_enter_data]
  apply List.map_congr_left
  intro slot _
  simp only [reservedStack, savedBase, savedOffset, BitVec.ofNat_add]
  congr 1
  change s.reg 2#5 - 592#64 + (480#64 + BitVec.ofNat 64 (8 * slot.index)) =
    s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * slot.index)
  bv_omega

theorem restore_data (s : CPU) : dataEvents restore s =
    frameSlots.map (fun slot => .read (s.reg 2#5 + BitVec.ofNat 64 (480 + 8 * slot.index)) .double) := by
  have widths : dataEvents restore s = dataEvents (callerLeave 480) s :=
    selectedData (callerLeave 480) 0 (fun i => decide (4 ≤ i)) s s ⟨rfl, rfl⟩ (by decide +kernel)
  rw [widths, caller_return_events]
  rfl

#print axioms entered_effect
#print axioms returned_effect

end Crypto.Ed25519.Sign.RISCV64
