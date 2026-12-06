import Proofs.BlsG2Add.RISCVFillNative
import Proofs.BlsG2Add.RISCVIdentity

set_option autoImplicit false
set_option maxRecDepth 17500
set_option maxHeartbeats 5900000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.BlsG2Double (zeroPair)
open Crypto.BlsG2Double.RISCV64 (testCycle)

def testedFirst (s : CPU) := identityDone s 9 22
def testedBoth (s : CPU) := identityDone (testedFirst s) 18 23

theorem identity_keeps (s : CPU) (source maskReg r : Reg)
    (before : (aesOps (testSetup source)).all (fun op => op.registerTarget != some r) = true)
    (body : (aesOps testCycle).all (fun op => op.registerTarget != some r) = true)
    (after : (masked maskReg).all (fun op => op.registerTarget != some r) = true) :
    (identityDone s source maskReg).reg r = s.reg r := by
  exact (keeps_reg (testDone s source) _ r after).trans
    ((loop_keeps_reg (testInit s source) _ r body 12).trans (execute_keeps_reg s _ r before))

private theorem from_first (s : CPU) (r : Reg) (present : r ∈ ([9,18,19,2,20,21] : List Reg)) :
    (testedFirst s).reg r = s.reg r := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact identity_keeps _ 9 22 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem from_second (s : CPU) (r : Reg) (present : r ∈ ([9,18,19,2,20,21,22] : List Reg)) :
    (identityDone s 18 23).reg r = s.reg r := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact identity_keeps _ 18 23 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

structure IdentityBoth {base : Addr} (c : Invocation base) (s t : CPU) : Prop where
  ready : AtWrapper c.cpu t 522
  memory : t.mem = s.mem
  firstMask : t.reg 22#5 = mask (zeroPair (inputValue (layout c.cpu) s.mem false 2))
  secondMask : t.reg 23#5 = mask (zeroPair (inputValue (layout c.cpu) s.mem true 2))
  xMask : t.reg 20#5 = s.reg 20#5
  yMask : t.reg 21#5 = s.reg 21#5

theorem identity_both {base : Addr} (c : Invocation base) {s : CPU} (ready : AtWrapper c.cpu s 458) :
    Path c.cpu s (identityEvents s 9 22 ++ identityEvents (testedFirst s) 18 23) (testedBoth s) ∧
      IdentityBoth c s (testedBoth s) := by
  obtain ⟨first,firstMem,firstPC,firstMask⟩ := identity_native c ready (by decide : (22#5 : Reg) ≠ 0#5)
    false ready.first exact_local_sites.1 exact_local_sites.2.1 (by decide +kernel)
  have afterFirst : AtWrapper c.cpu (testedFirst s) 490 :=
    adjust_pointer c ready first 490 firstPC (from_first _ 9 (by decide))
      (from_first _ 18 (by decide)) (from_first _ 19 (by decide)) (from_first _ 2 (by decide))
  obtain ⟨second,secondMem,secondPC,secondMask⟩ := identity_native c afterFirst
    (by decide : (23#5 : Reg) ≠ 0#5) true afterFirst.second (by decide +kernel) exact_local_sites.2.2.2.1
    (by decide +kernel)
  have afterSecond : AtWrapper c.cpu (testedBoth s) 522 :=
    adjust_pointer c afterFirst second 522 secondPC (from_second _ 9 (by decide))
      (from_second _ 18 (by decide)) (from_second _ 19 (by decide)) (from_second _ 2 (by decide))
  have seen : (testedBoth s).reg 23#5 = mask (zeroPair (inputValue (layout c.cpu) s.mem true 2)) := by
    rw [show (testedBoth s).reg 23#5 = _ from secondMask,show (testedFirst s).mem = s.mem from firstMem]
  exact ⟨first.append second,⟨afterSecond,secondMem.trans firstMem,
    (from_second (testedFirst s) 22 (by decide)).trans firstMask,seen,
    (from_second (testedFirst s) 20 (by decide)).trans (from_first s 20 (by decide)),
    (from_second (testedFirst s) 21 (by decide)).trans (from_first s 21 (by decide))⟩⟩

end Crypto.BlsG2Add.RISCV64
