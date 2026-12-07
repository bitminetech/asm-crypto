import Proofs.P256PointAffine.RISCVPowerBounds

namespace Crypto.P256.PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.RISCV64.Linked (Replay)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.PointLoad (read_written_limbs read_limbs_on)
open Crypto.P256.ModPow.RISCV64 (scopeAt destination stack)
open Crypto.BlsFp6Mul.RISCV64 (view_register)

set_option maxHeartbeats 7500000
set_option maxRecDepth 19000

attribute [local irreducible] openFrame seedFrame powerEntry

structure ThroughPower (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = base + 70#64
  sp : t.reg 2 = s.reg 2 - 176#64
  output : t.reg 9 = s.reg 10
  input : t.reg 18 = s.reg 11
  pool : t.reg 27 = (modulusTable base).base
  inverse : (readLimbs t.mem (t.reg 2)).value =
    Crypto.P256.ModPow.referenceValue prime (readLimbs s.mem (zArea s).base).value exponent
  rawOne : (readLimbs t.mem (t.reg 2 + 32#64)).value = 1
  outside : ∀ p, ¬(stackBuffer s).Contains p → t.mem.cells p = s.mem.cells p
  saved : ∀ p, (savedArea s).Contains p → t.mem.cells p = (openFrame s).mem.cells p

theorem Invocation.run_power {base : Addr} {s : CPU} (c : Invocation base s) :
    ∃ (t : CPU) (child : Crypto.P256.ModPow.RISCV64.Invocation (powerBase base)),
      Replay (imagesAt base) s (entryEvents s ++ child.trace) t ∧ ThroughPower base s t ∧
      child.cpu = powerView base (powerEntry s) ∧ Crypto.P256.ModPow.RISCV64.initialExponent child.cpu = exponent := by
  obtain ⟨start, opened, seeded, entry⟩ := c.enter_power
  obtain ⟨ready, modEq, zEq, exponentEq⟩ := c.power_ready start opened seeded entry
  let z := (readLimbs s.mem (zArea s).base).value
  have modulus : Crypto.P256.ModPow.RISCV64.initialModulus ready.invocation.cpu = prime := by
    change (readLimbs (powerView base (powerEntry s)).mem ((powerView base (powerEntry s)).reg 13)).value = _
    simpa only [powerView, view_register, view_limbs] using modEq
  have source : Crypto.P256.ModPow.RISCV64.initialBase ready.invocation.cpu = z := by
    change (readLimbs (powerView base (powerEntry s)).mem ((powerView base (powerEntry s)).reg 11)).value = _
    simpa only [powerView, view_register, view_limbs] using zEq
  have exp : Crypto.P256.ModPow.RISCV64.initialExponent ready.invocation.cpu = PointAffine.exponent := by
    change (readLimbs (powerView base (powerEntry s)).mem ((powerView base (powerEntry s)).reg 12)).value = _
    simpa only [powerView, view_register, view_limbs] using exponentEq
  obtain ⟨t, power, done⟩ := execute_power (powerEntry s) ready.invocation z rfl modulus source exp
  have prepSP : (powerEntry s).reg 2 = s.reg 2 - 176#64 := entry.stack.trans (seeded.stack.trans opened.stack)
  have sp : t.reg 2 = s.reg 2 - 176#64 := done.stack.trans prepSP
  have childStack : stack (powerEntry s) = nestedStack s := by
    change stackRegion ((powerEntry s).reg 2) 208 = regionSlice (stackRegion (s.reg 2) 384) 0 208
    rw [prepSP, stackRegion_slice _ _ _ _ (by decide)]
    change (⟨s.reg 2 - 176#64 - 208#64, 208⟩ : Region) = ⟨s.reg 2 - 384#64, 208⟩
    rw [BitVec.sub_sub]
    rfl
  have dest : destination (powerEntry s) = inverseArea s := by
    unfold destination inverseArea stackBuffer
    rw [entry.output, seeded.stack, opened.stack, stackRegion_slice _ _ _ _ (by decide)]
  have destWithin : ∀ p, (inverseArea s).Contains p → (stackBuffer s).Contains p :=
    regionSlice_inside (stackBuffer s) 208 32 c.stackRead.extent (by change 208 + 32 ≤ 384; decide)
  have childWithin : ∀ p, (nestedStack s).Contains p → (stackBuffer s).Contains p :=
    regionSlice_inside (stackBuffer s) 0 208 c.stackRead.extent (by change 0 + 208 ≤ 384; decide)
  have outside (p : Addr) (h : ¬(stackBuffer s).Contains p) :
      t.mem.cells p = s.mem.cells p := by
    refine (done.memory p ?_).trans (c.entry_outside opened seeded entry p h)
    change ¬((stack (powerEntry s)).Contains p ∨ (destination (powerEntry s)).Contains p)
    rw [childStack, dest]
    exact fun h' => h (h'.elim (childWithin p) (destWithin p))
  have oneBase : (oneArea s).base = (openFrame s).reg 2 + 32#64 := by
    rw [opened.stack]
    unfold oneArea stackBuffer
    rw [stackRegion_slice _ _ _ _ (by decide)]
    change s.reg 2 - 144#64 = s.reg 2 - 176#64 + 32#64
    bv_omega
  have tOne : t.reg 2 + 32#64 = (oneArea s).base := by rw [oneBase, sp, opened.stack]
  have rawFit : (oneArea s).Valid := regionSlice_valid (stackBuffer s) 240 32 c.stackRead.extent
    (by change 240 + 32 ≤ 384; decide)
  have avoiding (off len next span : Nat) (ordered : off + len ≤ next) (fits : next + span ≤ 384) :
      (regionSlice (stackBuffer s) off len).Disjoint (regionSlice (stackBuffer s) next span) :=
    regionSlices_disjoint _ _ _ _ _ c.stackRead.extent ordered fits
  have rawAG (p : Addr) (h : (oneArea s).Contains p) : t.mem.cells p = (powerEntry s).mem.cells p := by
    apply done.memory
    change ¬((stack (powerEntry s)).Contains p ∨ (destination (powerEntry s)).Contains p)
    rw [childStack, dest]
    intro both
    exact both.elim (fun child => avoiding 0 208 240 32 (by decide) (by decide) p ⟨child, h⟩)
      (fun inv => avoiding 208 32 240 32 (by decide) (by decide) p ⟨inv, h⟩)
  have raw : (readLimbs t.mem (t.reg 2 + 32#64)).value = 1 := by
    rw [tOne]
    have oneRead := read_limbs_on rawFit rawAG 0 (by change 0 + 32 ≤ 32; decide)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at oneRead
    change readLimbs t.mem (oneArea s).base = readLimbs (powerEntry s).mem (oneArea s).base at oneRead
    rw [oneRead, entry.mem, seeded.memory, oneBase]
    have exactOne : readLimbs (Crypto.P256.ModAdd.RISCV64.writeLimbs (openFrame s).mem
        ((openFrame s).reg 2 + 32#64) ordinaryOne) ((openFrame s).reg 2 + 32#64) = ordinaryOne :=
      read_written_limbs _ _ _
    rw [exactOne]
    rfl
  refine ⟨t, ready.invocation, start.append power, ⟨done.pc.trans entry.link, sp,
    done.output.trans (entry.parentOutput.trans (seeded.output.trans opened.output)),
    done.input.trans (entry.parentInput.trans (seeded.input.trans opened.input)),
    done.modulus.trans (entry.parentPool.trans (seeded.pool.trans
      (opened.pool.trans (congrArg (fun v => v + 0x7a8#64) c.pc)))),
    ?_, raw, outside, ?_⟩, rfl, exp⟩
  · have outputStack : (destination (powerEntry s)).base = t.reg 2 := by
      unfold destination
      rw [entry.output, seeded.stack, opened.stack, sp]
    rw [← outputStack]
    exact done.value
  · intro p h
    have after : t.mem.cells p = (powerEntry s).mem.cells p := by
      apply done.memory
      change ¬((stack (powerEntry s)).Contains p ∨ (destination (powerEntry s)).Contains p)
      rw [childStack, dest]
      intro both
      exact both.elim (fun child => avoiding 0 208 272 104 (by decide) (by decide) p ⟨child, h⟩)
        (fun inv => avoiding 208 32 272 104 (by decide) (by decide) p ⟨inv, h⟩)
    rw [after, entry.mem, seeded.memory]
    have delta := Crypto.ARM64.Imported.caller_outside_delta _ rawFit p
      (fun mem => avoiding 240 32 272 104 (by decide) (by decide) p ⟨mem, h⟩)
    rw [oneBase] at delta
    exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 4 _ delta

end Crypto.P256.PointAffine.RISCV64
