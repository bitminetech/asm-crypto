import Proofs.Ed25519PublicKey.RISCV64PointMulRegisters

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (read8_of_cell)

structure DoubleOutside (s : CPU) (p : Addr) : Prop where
  body : PointBodyProtected .doubling (doubleEntry s) p
  saved : 104 ≤ (p - savedBase (doubleEntry s)).toNat

structure AddOutside (s : CPU) (p : Addr) : Prop where
  body : PointBodyProtected .addition (addEntry (mulDoubled s)) p
  saved : 104 ≤ (p - savedBase (addEntry (mulDoubled s))).toNat

structure PointMulRoundOutside (s : CPU) (p : Addr) : Prop where
  double : DoubleOutside s p
  add : AddOutside s p
  select : 128 ≤ (p - (mulAdded s).reg 2#5).toNat

theorem mulDoubled_outside (s : CPU) (inv : PointMulIterationGeometry s) (p : Addr)
    (away : DoubleOutside s p) : (mulDoubled s).mem.cells p = s.mem.cells p :=
  (pointCore_outside .doubling (doubleEntry s) inv.beforeDouble p away.body away.saved).trans
    (congrArg (fun m : Arm64.Memory => m.cells p) (doubleEntry_args s).memory)

theorem mulAdded_outside (s : CPU) (inv : PointMulIterationGeometry s) (p : Addr)
    (double : DoubleOutside s p) (add : AddOutside s p) : (mulAdded s).mem.cells p = s.mem.cells p := by
  have body := pointCore_outside .addition (addEntry (mulDoubled s)) inv.beforeAdd p add.body add.saved
  have before := congrArg (fun m : Arm64.Memory => m.cells p) (addEntry_args (mulDoubled s)).memory
  exact body.trans (before.trans (mulDoubled_outside s inv p double))

private theorem latch_memory (s : CPU) : (afterScalarLatch s).mem = s.mem := by
  let next := (s.advance 2).put 18#5 (s.reg 18#5 + (-1#64))
  change ((Crypto.AES128CTR.RISCV64.Op.branchNonnegative 18#5 (-82#64)).step next).mem = _
  simp only [Crypto.AES128CTR.RISCV64.Op.step]
  split <;> rfl

set_option maxRecDepth 8192 in
theorem mulIteration_outside (s : CPU) (inv : PointMulIterationGeometry s) (p : Addr)
    (away : PointMulRoundOutside s p) : (mulIteration s).mem.cells p = s.mem.cells p := by
  let a := mulAdded s
  let m := mulMasked s
  have mask := pointMask_effect a
  have doubleSP := (pointCore_abi .doubling (doubleEntry s) inv.beforeDouble inv.doubleFrame).stack.trans
    (doubleEntry_args s).stack
  have addSP : a.reg 2#5 = s.reg 2#5 :=
    ((pointCore_abi .addition (addEntry (mulDoubled s)) inv.beforeAdd inv.addFrame).stack.trans
      (addEntry_args (mulDoubled s)).stack).trans doubleSP
  have valid : (m.reg 7#5).toNat + 128 < 2^64 := by
    rw [show m.reg 7#5 = _ from mask.start, addSP]
    exact inv.noWrap
  have bound : m.reg 28#5 = m.reg 7#5 + 128#64 := by
    rw [show m.reg 28#5 = _ from mask.limit, show m.reg 7#5 = _ from mask.start]
  have selection := selectLoop_effect m (scalarBit a) mask.mask bound valid 16 (by decide)
  have memory : (mulIteration s).mem = (mulSelected s).mem := latch_memory (mulSelected s)
  rw [memory, show (mulSelected s).mem = _ from selection.memory]
  have outside : 8 * 16 ≤ (p - m.reg 7#5).toNat := by
    rw [show m.reg 7#5 = _ from mask.start]
    exact away.select
  rw [writeWords_outside _ _ _ _ _ outside, show m.mem = a.mem from mask.memory]
  exact mulAdded_outside s inv p away.double away.add

private theorem recurrence (start : CPU) (n : Nat) :
    mulLoop start (n + 1) = mulIteration (mulLoop start n) := rfl

private theorem trace_agrees {α : Sort u} (observe : CPU → α) (states : Nat → CPU) (n : Nat)
    (interval : ∀ i < n, observe (states (i + 1)) = observe (states i)) :
    observe (states n) = observe (states 0) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (interval n (by omega)).trans (ih (fun i hi => interval i (by omega)))

attribute [local irreducible] mulIteration

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mulLoop_outside (start : CPU) (n : Nat) (p : Addr)
    (geometry : ∀ i < n, PointMulIterationGeometry (mulLoop start i))
    (away : ∀ i < n, PointMulRoundOutside (mulLoop start i) p) :
    (mulLoop start n).mem.cells p = start.mem.cells p :=
  trace_agrees (fun s => s.mem.cells p) (mulLoop start) n (fun i hi =>
    (congrArg (fun s : CPU => s.mem.cells p) (recurrence start i)).trans
      (mulIteration_outside (mulLoop start i) (geometry i hi) p (away i hi)))

theorem mulLoop_stack (start : CPU) (n : Nat)
    (geometry : ∀ i < n, PointMulIterationGeometry (mulLoop start i)) :
    (mulLoop start n).reg 2#5 = start.reg 2#5 :=
  trace_agrees (fun s => s.reg 2#5) (mulLoop start) n (fun i hi =>
    (congrArg (fun s : CPU => s.reg 2#5) (recurrence start i)).trans
      (mulIteration_reference (mulLoop start i) (geometry i hi)).stack)

attribute [local irreducible] mulAdded mulLoop

set_option maxRecDepth 8192 in
theorem mulRound_scalarByte (start : CPU) (n : Nat) (p : Addr)
    (geometry : ∀ i ≤ n, PointMulIterationGeometry (mulLoop start i))
    (previous : ∀ i < n, PointMulRoundOutside (mulLoop start i) p)
    (double : DoubleOutside (mulLoop start n) p) (add : AddOutside (mulLoop start n) p) :
    (mulAdded (mulLoop start n)).mem.read8 p = start.mem.read8 p := by
  apply read8_of_cell
  exact (mulAdded_outside _ (geometry n (by omega)) p double add).trans
    (mulLoop_outside start n p (fun i hi => geometry i (by omega)) previous)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem mulRound_basePoint (start : CPU) (n : Nat)
    (geometry : ∀ i ≤ n, PointMulIterationGeometry (mulLoop start i))
    (previous : ∀ i < n, ∀ j : Fin 128,
      PointMulRoundOutside (mulLoop start i) (start.reg 2#5 + 256#64 + BitVec.ofNat 64 j.val))
    (double : ∀ j : Fin 128,
      DoubleOutside (mulLoop start n) (start.reg 2#5 + 256#64 + BitVec.ofNat 64 j.val)) :
    pointAt (mulDoubled (mulLoop start n)) ((mulLoop start n).reg 2#5 + 256#64) =
      pointAt start (start.reg 2#5 + 256#64) := by
  rw [mulLoop_stack start n (fun i hi => geometry i (by omega))]
  apply pointAt_agrees
  intro j
  let addr := start.reg 2#5 + 256#64 + BitVec.ofNat 64 j.val
  exact (mulDoubled_outside _ (geometry n (by omega)) addr (double j)).trans
    (mulLoop_outside start n addr (fun i hi => geometry i (by omega)) (fun i hi => previous i hi j))

end Crypto.Ed25519.PublicKey.RISCV64
