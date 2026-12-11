import Proofs.BlsFp6NegStandard.RISCVSerial

namespace Crypto.BlsFp6NegStandard.RISCV64

open Crypto.BlsFp6Neg

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Add (Word)
open Crypto.BlsFp2Add.RISCV64 (reservedMemory)
open Crypto.AES128CTR.RISCV64 (runDecoded run_core run_keeps_register)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots frameSlot_index aligned_link)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Poly1305.RISCV64 (callerLeave savedBase frameSlotAddress savedOffset
  caller_return_memory caller_return_pc caller_return_stack caller_return_slot)

set_option maxRecDepth 8192 in
private theorem saved_word (s : CPU) (b : Boundary s) (mem : MemoryProgress s (thirdReturned s) 3) (i : Fin 13) :
    (thirdReturned s).mem.read64 ((savedArea s).base + BitVec.ofNat 64 (8 * i.val)) =
      s.reg (frameSlot i.val).register := by
  have same : (thirdReturned s).mem.read64 ((savedArea s).base + BitVec.ofNat 64 (8 * i.val)) =
      (reservedMemory s).read64 ((savedArea s).base + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    let p := (savedArea s).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    have held : (savedArea s).Contains p := by
      change (savedArea s).Contains ((savedArea s).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply caller_region_contains_offset _ (saved_valid s b)
      change 8 * i.val + j.val < 112
      have := i.isLt
      have := j.isLt
      omega
    exact mem.frame p (saved_outside_nested s b p held) (fun lane _ overlap =>
      b.separateOutput p ⟨saved_in_stack s b p held, coefficient_in_full b.dstValid lane overlap⟩)
  exact same.trans (writeWords_word _ _ _ 13 i.val i.isLt (by decide))

def leftInput (s : CPU) : Coefficients := readFp6 s.mem (left s).base

structure Outcome (s out : CPU) : Prop where
  statusCode : out.reg 10#5 = 0#64
  fixed : Fixed s out
  words : readFp6 out.mem (destination s).base = gatherFp6 (expectedCoefficient s)
  pc : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  restored : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  frame : ∀ p, ¬(destination s).Contains p → ¬(Crypto.BlsFp6NegStandard.RISCV64.stack s).Contains p → out.mem.cells p = s.mem.cells p

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
theorem serial (s : CPU) (b : Boundary s) : Outcome s (fullRun s) := by
  let body := thirdReturned s
  obtain ⟨live, memory⟩ := body_effect s b
  have epilogue : fullRun s = Crypto.Poly1305.RISCV64.execute (callerLeave 0) body := run_core _ _
  rw [epilogue]
  have sameMemory : (Crypto.Poly1305.RISCV64.execute (callerLeave 0) body).mem = body.mem :=
    caller_return_memory 0 body
  have sp : body.reg 2#5 = (savedArea s).base := live.stack
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have keeps : (runDecoded ((callerLeave 0).map .core) body).reg 10#5 = body.reg 10#5 := by
      apply run_keeps_register
      have checked : ((callerLeave 0).map Crypto.AES128CTR.RISCV64.Op.core).all
          (fun op => op.registerTarget.all (· != 10#5)) = true := by decide +kernel
      intro op member target
      have ok := List.all_eq_true.mp checked op member
      rw [target] at ok
      exact of_decide_eq_true ok
    exact ((run_core _ _).symm ▸ keeps).trans live.statusCode
  · intro r member
    have fixedLeave := preserves_fixed ((callerLeave 0).map .core) (by decide +kernel) body r member
    rw [run_core] at fixedLeave
    exact fixedLeave.trans (live.fixed r member)
  · rw [sameMemory]
    unfold readFp6
    exact congrArg gatherFp6 (funext fun lane => memory.words lane lane.isLt)
  · rw [caller_return_pc, sp]
    have zero : BitVec.ofNat 64 0 = 0#64 := rfl
    rw [zero, BitVec.add_zero]
    have link : body.mem.read64 (savedArea s).base = s.reg 1#5 := by
      simpa only [show BitVec.ofNat 64 (8 * (0 : Fin 13).val) = 0#64 from rfl, BitVec.add_zero] using
        saved_word s b memory 0
    rw [link]
    exact aligned_link _ b.evenLink
  · rw [caller_return_stack, sp]
    simp [savedArea, savedBase, BitVec.sub_add_cancel]
  · intro i
    have member : frameSlot i.val ∈ frameSlots := by
      have all : ∀ j : Fin 13, frameSlot j.val ∈ frameSlots := by decide +kernel
      exact all i
    rw [caller_return_slot _ _ _ member, frameSlotAddress, savedOffset, frameSlot_index, sp]
    simpa only [Nat.zero_add] using saved_word s b memory i
  · intro p output stk
    rw [sameMemory]
    exact clean_before_read s body b 3 memory p stk
      (fun lane _ hit => output (coefficient_in_full b.dstValid lane hit))

attribute [local irreducible] fullRun

set_option maxHeartbeats 1800000 in
theorem serial_reference (s : CPU) (b : Boundary s) :
    (readFp6 (fullRun s).mem (destination s).base).values =
      reference (leftInput s).bytes := by
  have lhs : (leftInput s).canonical := ⟨b.leftCanonical 0, b.leftCanonical 1, b.leftCanonical 2⟩
  have value := congrArg Coefficients.values (serial s b).words
  apply value.trans
  have same : gatherFp6 (expectedCoefficient s) = negateCoefficients (leftInput s) := rfl
  rw [same]
  exact coefficients_reference _ lhs

end Crypto.BlsFp6NegStandard.RISCV64
