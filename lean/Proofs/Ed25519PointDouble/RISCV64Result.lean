import Proofs.Ed25519PointDouble.RISCV64Execution

namespace Crypto.Ed25519.PointDouble.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace)
open Crypto.Ed25519.PointEncode (fields coordinate WellFormed)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def input (s : CPU) := pointAt s (inputRegion s).base
def output (entry s : CPU) := pointAt s (outputRegion entry).base

structure SerialResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  coordinates : (fields (output c.cpu out)).point = Crypto.Ed25519.PublicKey.double (fields (input c.cpu)).point
  valid : WellFormed (output c.cpu out)
  affine : (fromBytes (output c.cpu out)).affine =
    affineDouble (fromBytes (input c.cpu)).affine.1 (fromBytes (input c.cpu)).affine.2
  status : out.reg 10#5 = 0
  stack : out.reg 2#5 = c.cpu.reg 2#5
  link : out.pc = c.cpu.reg 1#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r
  outside : ∀ p, ¬ (borrow base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

theorem AtIndex.returnArea {base : Addr} {c : Invocation base} {s : CPU}
    (endAt : AtIndex c 14 s) : ByteArea s (s.reg 2#5) 496 := by
  have area := c.stack.slice 64 496 (by decide) (by decide) (by decide)
  have atStack : (stackRegion c.cpu).base + BitVec.ofNat 64 64 = s.reg 2#5 := by
    rw [endAt.stack]
    change c.cpu.reg 2#5 - 560#64 + 64#64 = c.cpu.reg 2#5 - 496#64
    bv_omega
  rw [← atStack]
  refine ⟨area.ram, area.aligned, fun j hj => endAt.read _ _ (area.read j hj), ?_⟩
  intro j hj
  rw [Arm64.Memory.canWrite, Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm endAt.perms]
  exact area.write j hj

theorem serial_doubling {base : Addr} (c : Invocation base) :
    ∃ out events, BorrowedSailTrace (borrow base c.cpu).protected c.cpu events out ∧
      events.length ≤ 2332 ∧ SerialResult c out := by
  obtain ⟨endOfCalls⟩ := progress c 14 (by decide)
  let s := endOfCalls.cpu
  have endAt := endOfCalls.index
  have tail : ReturnTail c s := ⟨endAt.pc, endAt.text, endAt.stack, endAt.saved⟩
  have back := tail.effect (endOfCalls.status (by decide))
  obtain ⟨endEvents, endRun, count, _⟩ :=
    tail.counted endAt.returnArea (c.permissions.preserved endAt.perms)
  have ran := endOfCalls.execution.append endRun
  have advance (i : Cursor) : Advances endOfCalls.history i :=
    let h := endOfCalls.advances i i.isLt
    ⟨h.1, h.2⟩
  have actual := stages_result endOfCalls.history advance
  have lastIndex : (14 : Fin 15) = Fin.last 14 := rfl
  rw [lastIndex, endOfCalls.current, endOfCalls.start, captureValues c, outputValues, endAt.out] at actual
  have final : output c.cpu (returned s) = output c.cpu s := by unfold output pointAt; rw [back.memory]
  have coords : (fields (output c.cpu (returned s))).point =
      Crypto.Ed25519.PublicKey.double (fields (input c.cpu)).point := final.symm ▸ actual
  have proved := layout_result c.inputValid coords
  refine ⟨returned s, _, ran, ?_, ⟨coords, proved.1, proved.2, back.status, back.stack, back.pc, back.saved, ?_, ?_⟩⟩
  · rw [List.length_append, count]
    have budget14 : budget 14 = 2317 := by decide +kernel
    have compute := endOfCalls.cost
    rw [budget14] at compute
    omega
  · intro r held
    refine (show (returned s).reg r = s.reg r from ?_).trans (endAt.platform r held)
    unfold returned
    apply Crypto.Ed25519.FePow.RISCV64.execute_keeps_register
    rcases held with rfl | rfl <;> decide +kernel
  · intro p apart
    exact ran.keepsUnwritable p (Bool.eq_false_iff.mpr (fun h => apart (c.permissions.write p h)))

#print axioms serial_doubling

end Crypto.Ed25519.PointDouble.RISCV64
