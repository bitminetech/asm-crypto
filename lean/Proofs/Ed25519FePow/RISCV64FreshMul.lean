import Proofs.Ed25519FePow.RISCV64FreshContract

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (Addr Access CPU Reg)
open Crypto.RISCV64.SailPort (ChunkCodePlacement ChunkPacked)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText forwardEven)
open Crypto.X25519.Mul.RISCV64 (Grants stackBase stackImage)
open Crypto.Poly1305.RISCV64 (Replay execute)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (aligned_link)
open Crypto.Ed25519.FeMul.RISCV64 (argumentPermutation permutation_facts native_registers)
open Crypto.Keccak256 (byteLength)

private abbrev childBytes := Crypto.Ed25519.FeMul.RISCV64.instructions
private abbrev childCode := Crypto.Ed25519.FeMul.RISCV64.program

structure ChildSite {base : Addr} (c : Invocation base) (square : Bool) (s : CPU) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (mulArgPC square)
  stack : s.reg 2#5 = localStack c.cpu
  wrapper : CallerText instructions base 196 s
  child : CallerText childBytes (base + 400#64) 670 s
  scratch : ByteArea s (stackRegion c.cpu).base 272

theorem ChildSite.grants {base : Addr} {c : Invocation base} {square : Bool} {s : CPU}
    (site : ChildSite c square s) : Grants (execute argumentPermutation (mulEntry square s)) := by
  have call := mulEntry_arguments square s
  obtain ⟨mem, sp, _, dst, left, right⟩ := permutation_facts (mulEntry square s)
  have spBase : (mulEntry square s).reg 2#5 = (stackRegion c.cpu).base + 64#64 :=
    call.stack.trans (site.stack.trans (localStack_from_bottom _))
  have leftArea : ByteArea s (s.reg 2#5 + leftOffset square) 32 := by
    rw [site.stack, localStack_from_bottom]
    cases square
    · simpa only [leftOffset, if_false, Bool.false_eq_true, BitVec.add_assoc] using
        (site.scratch.slice 128 32 (by decide) (by decide) (by decide))
    · simpa only [leftOffset, if_true, BitVec.add_assoc] using
        (site.scratch.slice 96 32 (by decide) (by decide) (by decide))
  have rightArea : ByteArea s (s.reg 2#5 + rightOffset square) 32 := by
    rw [site.stack, localStack_from_bottom]
    cases square
    · change ByteArea s ((stackRegion c.cpu).base + 64#64 + 0#64) 32
      rw [BitVec.add_zero]
      exact site.scratch.slice 64 32 (by decide) (by decide) (by decide)
    · simpa only [rightOffset, if_true, BitVec.add_assoc] using
        (site.scratch.slice 96 32 (by decide) (by decide) (by decide))
  have outArea : ByteArea s (s.reg 2#5 + resultOffset square) 32 := by
    rw [site.stack, localStack_from_bottom]
    cases square
    · simpa only [resultOffset, if_false, Bool.false_eq_true, BitVec.add_assoc] using
        (site.scratch.slice 96 32 (by decide) (by decide) (by decide))
    · simpa only [resultOffset, if_true, BitVec.add_assoc] using
        (site.scratch.slice 128 32 (by decide) (by decide) (by decide))
  have floor := site.scratch.slice 0 64 (by decide) (by decide) (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at floor
  have floorAt : stackBase (execute argumentPermutation (mulEntry square s)) = (stackRegion c.cpu).base := by
    change (execute argumentPermutation (mulEntry square s)).reg 2#5 - 64#64 = _
    rw [sp, spBase, BitVec.add_sub_cancel]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ((execute argumentPermutation (mulEntry square s)).reg 11#5).toNat % 8 = 0 ∧
      (execute argumentPermutation (mulEntry square s)).mem.canRead
        ((execute argumentPermutation (mulEntry square s)).reg 11#5) 32 = true
    rw [left, mem, call.left, call.memory]
    exact ⟨leftArea.aligned, leftArea.readable⟩
  · change ((execute argumentPermutation (mulEntry square s)).reg 12#5).toNat % 8 = 0 ∧
      (execute argumentPermutation (mulEntry square s)).mem.canRead
        ((execute argumentPermutation (mulEntry square s)).reg 12#5) 32 = true
    rw [right, mem, call.right, call.memory]
    exact ⟨rightArea.aligned, rightArea.readable⟩
  · rw [floorAt]; exact floor.aligned
  · rw [floorAt, mem, call.memory]; exact floor.readable
  · rw [floorAt, mem, call.memory]; exact floor.writable
  · change ((execute argumentPermutation (mulEntry square s)).reg 10#5).toNat % 8 = 0 ∧
      (execute argumentPermutation (mulEntry square s)).mem.canWrite
        ((execute argumentPermutation (mulEntry square s)).reg 10#5) 32 = true
    rw [dst, mem, call.result, call.memory]
    exact ⟨outArea.aligned, outArea.writable⟩

theorem ChildSite.entryPc {base : Addr} {c : Invocation base} {square : Bool} {s : CPU}
    (site : ChildSite c square s) : (mulEntry square s).pc = base + 400#64 := by
  rw [(mulEntry_arguments square s).pc, site.pc, BitVec.add_assoc]
  cases square <;> rfl

theorem ChildSite.childReady {base : Addr} {c : Invocation base} {square : Bool} {s : CPU}
    (site : ChildSite c square s) : CallerText childBytes (base + 400#64) 670 (mulEntry square s) := by
  have memory := (mulEntry_arguments square s).memory
  exact ⟨by simpa only [Crypto.Poly1305.RISCV64.loaded, memory] using site.child.loaded,
    site.child.ram, by rw [memory]; exact site.child.exec, site.child.length⟩

theorem ChildSite.placement {base : Addr} {c : Invocation base} {square : Bool} {s : CPU}
    (site : ChildSite c square s) : ChunkCodePlacement childBytes (base + 400#64) (mulEntry square s).mem := by
  have ready := site.childReady
  exact ⟨by have h := ready.ram; simpa only [show byteLength childBytes + 2 = 670 from by decide +kernel] using h,
    by have h := ready.exec; simpa only [show byteLength childBytes + 2 = 670 from by decide +kernel] using h,
    by unfold ChunkPacked; decide +kernel⟩

theorem ChildSite.native {base : Addr} {c : Invocation base} {square : Bool} {s : CPU}
    (site : ChildSite c square s) :
    ∃ trace, Replay childBytes (base + 400#64) (mulEntry square s) childCode trace (mulOutput square s) := by
  have ready := site.childReady
  have fetch : (mulEntry square s).mem.canExec (base + 400#64) (byteLength childBytes) = true := by
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
      (fun j jFit => (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp ready.exec j (by
        have : byteLength childBytes = 668 := by decide +kernel
        omega))
  exact Crypto.Ed25519.FeMul.RISCV64.native_trace _ site.entryPc ready.loaded
    ⟨forwardEven base 400 c.even (by decide), fetch⟩ site.grants

theorem execute_keeps_register (code : List Crypto.Poly1305.RISCV64.Op) (s : CPU) (r : Reg)
    (safe : code.all (fun op => decide (op.target ≠ some r)) = true) :
    (execute code s).reg r = s.reg r := by
  induction code generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at safe
    exact (ih (op.step s) safe.2).trans (op.keeps_register s r (of_decide_eq_true safe.1))

theorem mulEntry_preserved (square : Bool) (s : CPU) (r : Reg)
    (keep : r ≠ 1#5 ∧ r ≠ 10#5 ∧ r ≠ 11#5 ∧ r ≠ 12#5) :
    (mulEntry square s).reg r = s.reg r := by
  have safe : ∀ (k : Bool) (w : Reg), w ≠ 1#5 ∧ w ≠ 10#5 ∧ w ≠ 11#5 ∧ w ≠ 12#5 →
      (mulArgs k).all (fun op => decide (op.target ≠ some w)) = true := by decide +kernel
  exact execute_keeps_register _ _ _ (safe square r keep)

theorem mulOutput_preserved (square : Bool) (s : CPU) (r : Reg)
    (keep : r ≠ 1#5) (privateRegs : r ∉ Crypto.Ed25519.FeMul.RISCV64.localClobbers) :
    (mulOutput square s).reg r = s.reg r := by
  have others : ∀ x : Reg, x ∉ Crypto.Ed25519.FeMul.RISCV64.localClobbers →
      x ≠ 10#5 ∧ x ≠ 11#5 ∧ x ≠ 12#5 := by decide +kernel
  exact (native_registers (mulEntry square s) r privateRegs).trans
    (mulEntry_preserved square s r ⟨keep, others r privateRegs⟩)

private theorem stored_regions (m : Arm64.Memory) (p scratch target : Addr)
    (tmp value : Nat → Addr) (x : 64 ≤ (p - scratch).toNat) (y : 32 ≤ (p - target).toNat) :
    (Crypto.HMACSHA256.ARM64.writeWords (Crypto.HMACSHA256.ARM64.writeWords m scratch tmp 8)
      target value 4).cells p = m.cells p :=
  (writeWords_outside _ _ _ _ _ y).trans (writeWords_outside _ _ _ _ _ x)

attribute [local irreducible] mulOutput

set_option maxHeartbeats 1600000 in
theorem mulOutput_frame (square : Bool) (s : CPU) (p : Addr)
    (scratch : 64 ≤ (p - (s.reg 2#5 - 64#64)).toNat)
    (output : 32 ≤ (p - (s.reg 2#5 + resultOffset square)).toNat) :
    (mulOutput square s).mem.cells p = s.mem.cells p := by
  let a := mulEntry square s
  let b := execute argumentPermutation a
  have entry := mulEntry_arguments square s
  obtain ⟨mem, sp, _, _, _, _⟩ := permutation_facts a
  have ef : (mulOutput square s).mem =
      Crypto.HMACSHA256.ARM64.writeWords (stackImage b) (a.reg 12#5)
        (Crypto.X25519.Mul.RISCV64.nthWord (Crypto.X25519.Mul.RISCV64.answer b)) 4 := by
    simpa only [mulOutput] using (Crypto.Ed25519.FeMul.RISCV64.serial_result a).1
  have bMem : b.mem = s.mem := mem.trans entry.memory
  have bStack : b.reg 2#5 = s.reg 2#5 := sp.trans entry.stack
  have work : stackImage b = Crypto.HMACSHA256.ARM64.writeWords s.mem (s.reg 2#5 - 64#64)
      (Crypto.X25519.Mul.productWord (Crypto.X25519.Mul.RISCV64.inputA b)
        (Crypto.X25519.Mul.RISCV64.inputB b)) 8 := by
    unfold stackImage stackBase
    change Crypto.HMACSHA256.ARM64.writeWords b.mem (b.reg 2#5 - 64#64) _ 8 = _
    rw [bMem, bStack]
  rw [ef, work, show a.reg 12#5 = _ from entry.result]
  exact stored_regions _ _ _ _ _ _ scratch output

theorem ChildSite.out_pc {base : Addr} {c : Invocation base} {square : Bool} {s : CPU}
    (site : ChildSite c square s) : (mulOutput square s).pc = base + BitVec.ofNat 64 (mulReturnPC square) := by
  rw [(mulOutput_exact square s).2.2.2, site.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact aligned_link _ (forwardEven base (mulReturnPC square) c.even (by cases square <;> decide))

end Crypto.Ed25519.FePow.RISCV64
