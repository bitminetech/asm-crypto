import Proofs.Ed25519Verify.RISCV64ReducePair
import Proofs.Ed25519Sign.RISCV64Multiply

namespace Crypto.Ed25519.Verify.RISCV64.Multiply

open Crypto.RISCV64 (Addr CPU memoryEvent Access)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (MultiplierText Contained Environment Run)
open Crypto.Ed25519.PointMul.RISCV64
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)

abbrev mulBase (base : Addr) := base + 0x940#64

inductive Slot where
  | basePoint
  | publicKey

def Slot.output : Slot → Nat
  | .basePoint => 128
  | .publicKey => 256

def Slot.link : Slot → Nat
  | .basePoint => 248
  | .publicKey => 258

structure ABI (slot : Slot) (base : Addr) (root s : CPU) : Prop where
  pc : s.pc = mulBase base
  sp : s.reg 2#5 = root.reg 2#5 - 720#64
  output : s.reg 12#5 = s.reg 2#5 + BitVec.ofNat 64 slot.output
  link : s.reg 1#5 = base + BitVec.ofNat 64 slot.link

structure Input (slot : Slot) (base : Addr) (root s : CPU) (scope : BorrowScope) where
  baseAligned : base.toNat % 8 = 0
  frame : RootStack root s
  image : MultiplierText (mulBase base) s
  scalar : ReadArea scope s (scalarRegion s)
  point : ReadArea scope s (inputRegion s)
  inputAligned : (inputRegion s).base.toNat % 8 = 0
  inputValid : PointEncode.WellFormed (PointAdd.RISCV64.pointAt s (inputRegion s).base)
  linked : ∀ p, linkedText (mulBase base) p → scope.protected p
  coefficient : ∀ p, (coefficientRegion (mulBase base)).Contains p → scope.protected p
  owned : ∀ p, (workArea root).Contains p → scope.exclusive p
  scratchSeparate : ∀ p, (regionSlice (rootFrame root) 32 1248).Contains p → ¬shared (mulBase base) s p
  outputSeparate : ∀ p, (regionSlice (rootFrame root) (1280 + slot.output) 128).Contains p → ¬shared (mulBase base) s p

theorem geometry {slot base root s} (a : ABI slot base root s) :
    stackRegion s = regionSlice (rootFrame root) 32 1248 ∧
      outputRegion s = regionSlice (rootFrame root) (1280 + slot.output) 128 := by
  refine ⟨(childSlice a.sp (n := 1248) (by decide)).symm, ?_⟩
  rw [slotSlice a.sp]
  unfold Crypto.Ed25519.Verify.RISCV64.slot outputRegion
  rw [a.output]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def admit {slot base root s scope} (a : ABI slot base root s) (i : Input slot base root s scope) :
    Call (mulBase base) := by
  have stack := (geometry a).1
  have output := (geometry a).2
  have stackArea : ByteArea s (stackRegion s).base 1248 := by
    rw [stack]
    exact i.frame.slice 32 1248 (by decide) (by decide) (by decide)
  have outArea : ByteArea s (outputRegion s).base 128 := by
    rw [output]
    exact i.frame.slice (1280 + slot.output) 128 (by cases slot <;> decide) (by decide) (by cases slot <;> decide)
  have sp : (s.reg 2#5).toNat = (root.reg 2#5).toNat - 720 := by
    rw [a.sp, BitVec.toNat_sub_of_le (by change 720 ≤ (root.reg 2#5).toNat; have := i.frame.enough; omega)]
    rfl
  refine ⟨s, a.pc, Crypto.Poly1305.RISCV64.aligned_add _ _ i.baseAligned (by decide),
    i.image.text, i.image.add, i.image.double, i.image.addField, i.image.doubleField, stackArea,
    by rw [sp]; have := i.frame.enough; omega, by rw [sp]; have := i.frame.enough; have := i.frame.aligned; omega,
    i.scalar.ram, i.scalar.read, i.point.ram, i.inputAligned, i.point.read,
    i.image.coefficient, i.image.coefficientRead, i.image.coefficientLoaded, outArea.ram, outArea.aligned,
    fun p h => i.frame.writable p (Crypto.HMACSHA256.regionSlice_inside _ _ _ i.frame.ram.noWrap
      (by change 1280 + slot.output + 128 ≤ 2000; cases slot <;> decide) p (output ▸ h)),
    by rw [a.link]; exact even_add (by have := i.baseAligned; omega) slot.link (by cases slot <;> decide),
    fun p h => i.scratchSeparate p (stack ▸ h), fun p h => i.outputSeparate p (output ▸ h), ?_, i.inputValid⟩
  rw [stack, output]
  exact regionSlices_disjoint _ 32 1248 (1280 + slot.output) 128 i.frame.ram.noWrap
    (by cases slot <;> decide) (by change 1280 + slot.output + 128 ≤ 2000; cases slot <;> decide)

theorem contained {slot base root s scope} (a : ABI slot base root s) (i : Input slot base root s scope) :
    Contained (borrow (mulBase base) (admit a i).cpu) scope := by
  obtain ⟨scratch, dest⟩ := geometry a
  have valid : (workArea root).Valid := by
    change ((rootFrame root).base + 0#64).toNat + 1888 ≤ 2^64
    simpa only [BitVec.add_zero] using
      (i.frame.ram.offset (by decide : 0 + 1888 ≤ 2000) (by decide)).noWrap
  have inside {off n p} (fit : off + n ≤ 1888) (h : (regionSlice (rootFrame root) off n).Contains p) :
      scope.exclusive p := by
    apply i.owned p
    apply Crypto.HMACSHA256.regionSlice_inside (workArea root) off n valid fit p
    simpa only [workArea, regionSlice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h
  have writes (p : Addr) (h : (borrow (mulBase base) s).exclusive p) : scope.exclusive p :=
    h.elim (fun h => inside (by decide : 32 + 1248 ≤ 1888) (scratch ▸ h))
      (fun h => inside (by cases slot <;> decide : 1280 + slot.output + 128 ≤ 1888) (dest ▸ h))
  refine ⟨?_, writes⟩
  intro p h
  change (borrow (mulBase base) s).protected p at h
  rcases h with (h | h | h | h) | h
  · exact i.linked p h
  · exact i.coefficient p h
  · exact i.scalar.holds p h
  · exact i.point.holds p h
  · exact .inr (writes p h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem paired {childBase parentA parentB} (a b : PointMul.RISCV64.Call childBase)
    (same : PointMul.RISCV64.SamePublic a b)
    (insideA : Contained (PointMul.RISCV64.borrow childBase a.cpu) parentA)
    (insideB : Contained (PointMul.RISCV64.borrow childBase b.cpu) parentB)
    (envA : Environment parentA) (envB : Environment parentB) (tickA tickB : Nat)
    (m n : Machine) (boardA : ScalarBoard m) (boardB : ScalarBoard n)
    (stateA : StateAgrees m a.cpu) (stateB : StateAgrees n b.cpu) :
    ∃ u v nextA nextB events, events.length ≤ PointMul.RISCV64.instructionBound ∧
      Run envA tickA m a.cpu events nextA u ∧ Run envB tickB n b.cpu events nextB v ∧
      StateAgrees nextA u ∧ StateAgrees nextB v ∧
      SystemRegistersAgree m nextA ∧ SystemRegistersAgree n nextB ∧
      PointMul.RISCV64.ReferenceResult a u ∧ PointMul.RISCV64.ReferenceResult b v ∧
      (∀ e ∈ events, ∀ access ∈ e, CallAccess (PointMul.RISCV64.borrow childBase a.cpu) (memoryEvent access)) ∧
      (∀ e ∈ events, ∀ access ∈ e, CallAccess (PointMul.RISCV64.borrow childBase b.cpu) (memoryEvent access)) := by
  let l := insideA.environment envA tickA
  let r := insideB.environment envB tickB
  let ea : a.Environment := ⟨l.schedule, l.event, l.permitted, m, boardA, stateA⟩
  let eb : b.Environment := ⟨r.schedule, r.event, r.permitted, n, boardB, stateB⟩
  obtain ⟨_, _, events, pathA, pathB, count, valueA, valueB⟩ := PointMul.RISCV64.serialPairedResult same
  obtain ⟨u, ⟨nextA, ranA, agreesA, sysA⟩, resultA, grantsA⟩ :=
    PointMul.RISCV64.scheduledResult a ea pathA valueA
  obtain ⟨v, ⟨nextB, ranB, agreesB, sysB⟩, resultB, grantsB⟩ :=
    PointMul.RISCV64.scheduledResult b eb pathB valueB
  exact ⟨u, v, nextA, nextB, events, count,
    by simpa only [Nat.add_zero] using insideA.embed envA tickA ranA,
    by simpa only [Nat.add_zero] using insideB.embed envB tickB ranB,
    agreesA, agreesB, sysA, sysB, resultA, resultB, grantsA, grantsB⟩

end Crypto.Ed25519.Verify.RISCV64.Multiply
