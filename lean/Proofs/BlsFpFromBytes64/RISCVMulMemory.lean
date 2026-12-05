import Proofs.BlsFpFromBytes64.RISCVMulPath

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpMul.RISCV64 (writeLimbs)
open Crypto.Kzg.FrMul.RISCV64 (savedMemory save_outside stackRegion)
open Crypto.BlsFp2Mul (fieldRegion FieldWrite)

theorem backing_preserves {base : Addr} (c : Invocation base) {t u : CPU} {i : Stage}
    (fixed : Pointers c.cpu t) (call : Entered i base t u) (p : Addr)
    (outside : ¬(childFrame c.cpu).Contains p) :
    (savedMemory u).cells p = t.mem.cells p := by
  have frame : stackRegion u = childFrame c.cpu := child_stack_exact fixed call
  rw [← call.memory]
  exact save_outside u (by rw [frame]; exact child_frame_valid c) p (by rwa [frame])

theorem multiplication_store {base : Addr} (c : Invocation base) {t u v : CPU} {i : Stage} {words : Words}
    (fixed : Pointers c.cpu t) (stage : MultiplyPath c i t u v words) :
    FieldWrite (savedMemory u) v.mem (childOutput c.cpu i).base words := by
  rw [stage.native.memory, (child_pointers fixed stage.call).1]
  apply FieldWrite.of_store
  cases i
  · exact child_output_valid c .low
  · exact child_output_valid c .high
  · exact c.outputValid

theorem multiplication_preserves {base : Addr} (c : Invocation base) {t u v : CPU} {i : Stage} {words : Words}
    (fixed : Pointers c.cpu t) (stage : MultiplyPath c i t u v words) (p : Addr)
    (outsideFrame : ¬(childFrame c.cpu).Contains p) (outsideOut : ¬(childOutput c.cpu i).Contains p) :
    v.mem.cells p = t.mem.cells p := by
  have area : fieldRegion (childOutput c.cpu i).base = childOutput c.cpu i := by cases i <;> rfl
  have untouched := (multiplication_store c fixed stage).outside p (by rwa [area])
  exact untouched.trans (backing_preserves c fixed stage.call p outsideFrame)

end Crypto.BlsFpFromBytes64.RISCV64
