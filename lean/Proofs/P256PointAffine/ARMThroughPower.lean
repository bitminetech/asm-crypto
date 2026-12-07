import Proofs.P256PointAffine.ARMPowerBounds
import Proofs.P256PointAffine.ARMFourProducts

namespace Crypto.P256.PointAffine.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_written_limbs read_limbs_on)
open Crypto.P256.ModPow.ARM64 (scopeAt leftInput destination stack)
open Crypto.BlsFp12Mul.ARM64 (view_reg)

set_option maxHeartbeats 7500000
set_option maxRecDepth 19000

structure ThroughPower (base : BitVec 64) (s t : State) : Prop where
  pc : t.pc = base + 80#64
  live : t.status = .Running
  sp : t.sp = s.sp - 160#64
  output : t.readReg64 .x19 = s.readReg64 .x0
  input : t.readReg64 .x20 = s.readReg64 .x1
  pool : t.readReg64 .x28 = (modulusTable base).base
  inverse : value t .inverse =
    Crypto.P256.ModPow.referenceValue prime (readLimbs s.mem (zArea s).base).value exponent
  rawOne : value t .rawOne = 1
  outside : ∀ p, ¬(stackBuffer s).Contains p → t.mem.cells p = s.mem.cells p
  saved : ∀ p, (savedArea s).Contains p → t.mem.cells p = (openFrame s).mem.cells p

theorem Invocation.run_power {base : BitVec 64} {s : State} (c : Invocation base s) :
    ∃ (t : State) (power : Crypto.P256.ModPow.ARM64.Invocation (powerBase base)),
      LinkedExecution (imageAt base) s (entryEvents s ++ power.trace) t ∧ ThroughPower base s t ∧
      power.cpu = powerView base (powerEntry s) ∧
      Crypto.P256.ModPow.ARM64.exponentInput power.cpu = PointAffine.exponent := by
  obtain ⟨prep, opened, seeded, entry⟩ := c.enter_power
  obtain ⟨ready, modEq, zEq, exponentEq⟩ := c.power_ready prep opened seeded entry
  let z := (readLimbs s.mem (zArea s).base).value
  have modulus : Crypto.P256.ModPow.ARM64.modulusValue ready.invocation.cpu = prime := by
    change (readLimbs (powerView base (powerEntry s)).mem ((powerView base (powerEntry s)).readReg64 .x3)).value = _
    simpa only [powerView, view_reg, view_limbs] using modEq
  have source : Crypto.P256.ModPow.ARM64.originalBase ready.invocation.cpu = z := by
    change (readLimbs (powerView base (powerEntry s)).mem ((powerView base (powerEntry s)).readReg64 .x1)).value = _
    simpa only [powerView, view_reg, view_limbs] using zEq
  have exp : Crypto.P256.ModPow.ARM64.exponentInput ready.invocation.cpu = PointAffine.exponent := by
    change (readLimbs (powerView base (powerEntry s)).mem ((powerView base (powerEntry s)).readReg64 .x2)).value = _
    simpa only [powerView, view_reg, view_limbs] using exponentEq
  obtain ⟨t, power, done⟩ := execute_power (powerEntry s) ready.invocation z rfl modulus source exp
  have prepSP : (powerEntry s).sp = s.sp - 160#64 := entry.frame.stack.trans (seeded.frame.stack.trans opened.stack)
  have sp : t.sp = s.sp - 160#64 := done.frame.stack.trans prepSP
  have childStack : stack (powerEntry s) = nestedStack s := by
    change stackRegion (powerEntry s).sp 160 = regionSlice (stackRegion s.sp 320) 0 160
    rw [prepSP, stackRegion_slice _ _ _ _ (by decide)]
    change (⟨s.sp - 160#64 - 160#64, 160⟩ : Region) = ⟨s.sp - 320#64, 160⟩
    rw [BitVec.sub_sub]
    rfl
  have dest : destination (powerEntry s) = inverseArea s := by
    unfold destination inverseArea stackBuffer
    rw [entry.output, seeded.frame.stack, opened.stack, stackRegion_slice _ _ _ _ (by decide)]
  have destWithin := regionSlice_inside (stackBuffer s) 160 32 c.stackRead.valid (by change 160 + 32 ≤ 320; decide)
  have childWithin := regionSlice_inside (stackBuffer s) 0 160 c.stackRead.valid (by change 0 + 160 ≤ 320; decide)
  have outside (p : BitVec 64) (h : ¬(stackBuffer s).Contains p) :
      t.mem.cells p = s.mem.cells p := by
    refine (done.memory p ?_).trans (c.entry_outside opened seeded entry p h)
    change ¬((stack (powerEntry s)).Contains p ∨ (destination (powerEntry s)).Contains p)
    rw [childStack, dest]
    exact fun h' => h (h'.elim (childWithin p) (destWithin p))
  have oneBase : (oneArea s).base = (openFrame s).sp + 32#64 := by
    rw [opened.stack]
    unfold oneArea stackBuffer
    rw [stackRegion_slice _ _ _ _ (by decide)]
    change s.sp - 128#64 = s.sp - 160#64 + 32#64
    bv_omega
  have tOne : slotAddress t .rawOne = (oneArea s).base := by
    rw [oneBase]
    change t.sp + 32#64 = (openFrame s).sp + 32#64
    rw [sp, opened.stack]
  have rawFit : (oneArea s).Valid := regionSlice_valid (stackBuffer s) 192 32 c.stackRead.valid (by change 192 + 32 ≤ 320; decide)
  have childRaw := regionSlices_disjoint (stackBuffer s) 0 160 192 32 c.stackRead.valid (by decide)
    (by change 192 + 32 ≤ 320; decide)
  have inverseRaw := regionSlices_disjoint (stackBuffer s) 160 32 192 32 c.stackRead.valid (by decide)
    (by change 192 + 32 ≤ 320; decide)
  have rawAG (p : BitVec 64) (h : (oneArea s).Contains p) : t.mem.cells p = (powerEntry s).mem.cells p := by
    apply done.memory
    change ¬((stack (powerEntry s)).Contains p ∨ (destination (powerEntry s)).Contains p)
    rw [childStack, dest]
    exact fun caseH => caseH.elim (fun child => childRaw _ ⟨child, h⟩) (fun inv => inverseRaw _ ⟨inv, h⟩)
  have raw : value t .rawOne = 1 := by
    unfold value
    rw [tOne]
    have oneRead := read_limbs_on rawFit rawAG 0 (by change 0 + 32 ≤ 32; decide)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at oneRead
    rw [oneRead, entry.memory, seeded.memory, oneBase, read_written_limbs]
    rfl
  have childSaved := regionSlices_disjoint (stackBuffer s) 0 160 224 96 c.stackRead.valid (by decide)
    (by change 224 + 96 ≤ 320; decide)
  have inverseSaved := regionSlices_disjoint (stackBuffer s) 160 32 224 96 c.stackRead.valid (by decide)
    (by change 224 + 96 ≤ 320; decide)
  have rawSaved := regionSlices_disjoint (stackBuffer s) 192 32 224 96 c.stackRead.valid (by decide)
    (by change 224 + 96 ≤ 320; decide)
  refine ⟨t, ready.invocation, prep.append power, ⟨done.pc.trans entry.link, done.live, sp,
    done.frame.output.trans (entry.frame.output.trans (seeded.frame.output.trans opened.output)),
    done.frame.input.trans (entry.frame.input.trans (seeded.frame.input.trans opened.input)),
    done.frame.modulus.trans (entry.frame.modulus.trans (seeded.frame.modulus.trans opened.modulus)),
    ?_, raw, outside, ?_⟩, rfl, exp⟩
  · unfold value
    change (readLimbs t.mem t.sp).value = _
    have outputStack : (powerEntry s).readReg64 .x0 = t.sp := by
      rw [entry.output, done.frame.stack, ← entry.frame.stack]
    rw [← outputStack]
    exact done.value
  · intro p h
    have after : t.mem.cells p = (powerEntry s).mem.cells p := by
      apply done.memory
      change ¬((stack (powerEntry s)).Contains p ∨ (destination (powerEntry s)).Contains p)
      rw [childStack, dest]
      exact fun caseH => caseH.elim (fun child => childSaved _ ⟨child, h⟩) (fun inv => inverseSaved _ ⟨inv, h⟩)
    rw [after, entry.memory, seeded.memory]
    have delta := Crypto.ARM64.Imported.caller_outside_delta _ rawFit p (fun mem => rawSaved p ⟨mem, h⟩)
    rw [oneBase] at delta
    exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 4 _ delta

end Crypto.P256.PointAffine.ARM64
