import Proofs.KzgFrInverse.ARMScan
import Proofs.KzgFrInverse.ARMProductMemory

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.Kzg.FrPow (ExponentWords inverseWords)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_outside)
open Crypto.Kzg.FrMul (referenceValue)

def exponentRegion (s : State) : Region := ⟨s.readReg64 .x20, 32⟩

structure RoundResources (base : Word) (s : State) (e : ExponentWords := inverseWords) : Prop where
  powerCode : (imageAt base .power).CodeLoaded s.mem
  productCode : (imageAt base .product).CodeLoaded s.mem
  live : s.status = .Running
  areas : ProductAreas base s
  productMemory : ProductMemory base s
  exponent : ExponentMemory s e
  exponentValid : (exponentRegion s).Valid
  exponentSeparate : (accumulatorRegion s).Disjoint (exponentRegion s)

theorem RoundResources.after_control {base : Word} {s t : State} {e : ExponentWords}
    (r : RoundResources base s e) (frame : ControlFrame s t) : RoundResources base t e := by
  have accum : accumulatorRegion t = accumulatorRegion s := by simp [accumulatorRegion, frame.stack]
  have exponent : exponentRegion t = exponentRegion s := by simp [exponentRegion, frame.exponent]
  refine ⟨?_, ?_, frame.status.trans r.live, r.areas.same_stack frame.stack,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, r.exponent.keep frame.exponent frame.memory, ?_, ?_⟩
  · simpa only [frame.memory] using r.powerCode
  · simpa only [frame.memory] using r.productCode
  · simpa only [frame.memory, frame.stack] using r.productMemory.leftRead
  · simpa only [frame.memory, frame.stack] using r.productMemory.copyRead
  · simpa only [frame.memory, frame.stack] using r.productMemory.leftWrite
  · simpa only [frame.memory] using r.productMemory.poolRead
  · simpa only [frame.memory] using r.productMemory.poolInverseRead
  · simpa only [frame.memory] using r.productMemory.poolValues
  · simpa only [frame.memory] using r.productMemory.poolInverse
  · simpa only [frame.memory, frame.stack] using r.productMemory.leftCanonical
  · simpa only [frame.memory, frame.stack] using r.productMemory.copyCanonical
  · simpa only [exponent] using r.exponentValid
  · simpa only [accum, exponent] using r.exponentSeparate

attribute [local irreducible] ProductSite.result

theorem RoundResources.after_product {base : Word} {s : State} {e : ExponentWords} (r : RoundResources base s e)
    (site : ProductSite) (atSite : s.pc = powerBase base + BitVec.ofNat 64 site.prepareOffset) :
    let t := site.result s
    (∃ events, LinkedExecution (imageAt base) s events t) ∧ RoundResources base t e ∧
      t.pc = s.pc + 16#64 ∧ t.sp = s.sp ∧
      t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x21 = s.readReg64 .x21 ∧
      (readLimbs t.mem (t.sp + 32#64)).value = (readLimbs s.mem (s.sp + 32#64)).value ∧
      (readLimbs t.mem t.sp).value = referenceValue (readLimbs s.mem s.sp).value
        (readLimbs s.mem (s.sp + site.rightOffset.zeroExtend 64)).value := by
  let t := site.result s
  have operands := r.productMemory.operands site atSite
  obtain ⟨events, run⟩ := site.linked_product atSite r.powerCode r.productCode r.live operands
  obtain ⟨_, _, _, pc, status, sp, regs⟩ := site.serial_product s (powerBase base) atSite operands
  obtain ⟨⟨words, mem⟩, nextMemory, copy, value⟩ := r.productMemory.after_product r.areas site atSite
  have x19 : t.readReg64 .x19 = s.readReg64 .x19 := regs 0
  have x20 : t.readReg64 .x20 = s.readReg64 .x20 := regs 1
  have x21 : t.readReg64 .x21 = s.readReg64 .x21 := regs 2
  have accum : accumulatorRegion (site.result s) = accumulatorRegion s := by
    simp [accumulatorRegion, sp]
  have exp : exponentRegion (site.result s) = exponentRegion s := by simp [exponentRegion, show (site.result s).readReg64 .x20 = _ from x20]
  have expPC (i : Nat) : exponentAddress t i = exponentAddress s i := by simp [exponentAddress, x20]
  have exponent : ExponentMemory t e := by
    constructor
    · intro i bounded
      rw [mem, expPC]
      exact writeWords_canRead _ _ _ _ _ _ (r.exponent.readable i bounded)
    · intro i bounded
      rw [mem, expPC]
      have away : 8 * (i / 64) + 8 ≤ (exponentRegion s).bytes := by
        change 8 * (i / 64) + 8 ≤ 32
        omega
      exact (write_read_other s.mem words (accumulatorRegion s) (exponentRegion s) rfl r.areas.acc
        r.exponentValid r.exponentSeparate _ away).trans (r.exponent.literal i bounded)
  refine ⟨⟨events, run⟩, ⟨run.keeps_code r.powerCode, run.keeps_code r.productCode, status.trans r.live,
    r.areas.same_stack sp, nextMemory, exponent, ?_, ?_⟩, pc, sp, x19, x21, congrArg Words.value copy, value⟩
  · simpa only [exp] using r.exponentValid
  · simpa only [accum, exp] using r.exponentSeparate

def AccumulatorFrame (s out : State) : Prop :=
  ∀ p, 32 ≤ (p - s.sp).toNat → out.mem.cells p = s.mem.cells p

theorem AccumulatorFrame.trans {s t out : State} (a : AccumulatorFrame s t) (b : AccumulatorFrame t out)
    (stack : t.sp = s.sp) : AccumulatorFrame s out := by
  intro p outside
  have apart : 32 ≤ (p - t.sp).toNat := stack.symm ▸ outside
  exact (b p apart).trans (a p outside)

theorem product_writes_accumulator {base : Word} {s : State} {e : ExponentWords} (r : RoundResources base s e)
    (site : ProductSite) (pc : s.pc = powerBase base + BitVec.ofNat 64 site.prepareOffset) :
    AccumulatorFrame s (site.result s) := by
  obtain ⟨words, mem, _, _⟩ := site.serial_product s (powerBase base) pc (r.productMemory.operands site pc)
  intro p outside
  rw [mem, writeLimbs]
  exact writeWords_outside _ _ _ 4 _ outside

end Crypto.Kzg.FrInverse.ARM64
