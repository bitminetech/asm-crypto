import Proofs.BlsG2Add.X86ShortBounds
import Proofs.BlsFp6Mul.X86Context

set_option autoImplicit false

namespace Crypto.BlsG2Add.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.BlsFp6Neg (fp2_bytes_agree)
open Crypto.BlsFp6Mul.X86_64 (byte_from_cells)
open Crypto.BlsFp12Conjugate (words_agree)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

structure AtWrapper {base : Val} (c : Invocation base) (s : Cpu) (off : Nat) : Prop where
  ready : BeforeSite base c s off
  pool : Context base s

theorem Placed.frame {base : Val} (c : Invocation base) {s t : Cpu}
    (placed : Placed c.cpu s)
    (unchanged : ∀ i p, (imageRegion c.cpu i).Contains p →
      (byteView t.mem).cells p = (byteView s.mem).cells p) : Placed c.cpu t := by
  constructor
  intro image i inside
  have same := unchanged image _ (caller_region_contains_offset _ (c.codeExtent image) _ inside)
  exact (congrArg UInt8.ofBitVec (byte_from_cells same)).trans (placed.images image i inside)

theorem Context.frame {base : Val} (c : Invocation base) {s t : Cpu}
    (ctx : Context base s)
    (unchanged : ∀ op p, (arithmeticPool base op).Contains p → (byteView t.mem).cells p = (byteView s.mem).cells p) :
    Context base t := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← ctx.modulus]
    apply words_agree _ _
    · have fit := c.poolValid
      change (poolRegion base).base.toNat + 56 ≤ 2^64 at fit
      change (poolRegion base).base.toNat + 48 ≤ 2^64
      omega
    · intro p inside
      apply unchanged .multiply
      change (poolRegion base).base.toNat ≤ p.toNat ∧ p.toNat < (poolRegion base).base.toNat + 48 at inside
      change (poolRegion base).base.toNat ≤ p.toNat ∧ p.toNat < (poolRegion base).base.toNat + 56
      exact ⟨inside.1, by have := inside.2; omega⟩
  · intro op
    rw [← ctx.arithmetic op]
    apply words_agree _ _
    · cases op
      · exact c.arithmeticValid .add
      · exact c.arithmeticValid .subtract
      · have fit := c.arithmeticValid .multiply
        change (arithmeticPool base .multiply).base.toNat + 56 ≤ 2^64 at fit
        change (arithmeticPool base .multiply).base.toNat + 48 ≤ 2^64
        omega
    · intro p inside
      apply unchanged op p
      cases op
      · exact inside
      · exact inside
      · have fit : p.toNat < (arithmeticPool base .multiply).base.toNat + 48 := inside.2
        exact ⟨inside.1, by change _ < (arithmeticPool base .multiply).base.toNat + 56; omega⟩
  · rw [← ctx.inverse, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact unchanged .multiply _ (caller_region_contains_offset _ c.poolValid _ (by change 48 + j.val < 56; have := j.isLt; omega))

theorem StageEffect.keeps_placed {base : Val} (c : Invocation base) {s t : Cpu} {stage : Stage}
    (effect : StageEffect (layout c.cpu) stage (byteView s.mem) (byteView t.mem))
    (placed : Placed c.cpu s) : Placed c.cpu t :=
  placed.frame c (fun image p hit => effect.frame p (fun h => c.stackCode image p ⟨spill_inside c p h, hit⟩)
    (fun h => c.stackCode image p ⟨work_inside c p (workSlot_inside (layout_valid c) stage.output p h), hit⟩))

theorem StageEffect.keeps_pool {base : Val} (c : Invocation base) {s t : Cpu} {stage : Stage}
    (effect : StageEffect (layout c.cpu) stage (byteView s.mem) (byteView t.mem))
    (ctx : Context base s) : Context base t :=
  ctx.frame c (fun op p hit => effect.frame p (fun h => c.stackArithmetic op p ⟨spill_inside c p h, hit⟩)
    (fun h => c.stackArithmetic op p ⟨work_inside c p (workSlot_inside (layout_valid c) stage.output p h), hit⟩))

theorem call_outside {base : Val} (c : Invocation base) {s entered : Cpu} {site : Nat}
    (pushed : entered.mem = s.mem.writeSize .q (callSlot c.cpu).base (resume base site))
    (p : Val) (away : ¬(layout c.cpu).spill.Contains p) :
    (byteView entered.mem).cells p = (byteView s.mem).cells p := by
  rw [pushed]
  have same := Crypto.HMACSHA256.X86_64.store64_outside s.mem (callSlot c.cpu).base (resume base site) p
    (caller_outside_delta _ (call_slot_valid c) p (fun hit => away (call_slot_inside c p hit)))
  exact congrArg (fun value => some (none, value)) same

theorem call_operand {base : Val} (c : Invocation base) {s entered : Cpu} {site : Nat}
    (pushed : entered.mem = s.mem.writeSize .q (callSlot c.cpu).base (resume base site))
    (a : Operand) :
    operandValue (layout c.cpu) (byteView entered.mem) a = operandValue (layout c.cpu) (byteView s.mem) a := by
  unfold operandValue
  apply congrArg Crypto.BlsFp2Add.Coefficients.values
  apply fp2_bytes_agree _ _
  · rw [operand_pair]
    exact (region_operand c a).1
  · intro p hit
    apply call_outside c pushed p
    rw [operand_pair] at hit
    exact fun spill => fp2_outside_child c a p ⟨spill, hit⟩

theorem child_pc {base : Val} {start curr : Cpu} {stage : Stage}
    (go : Located base start curr stage) :
    curr.rip = base + BitVec.ofInt 64 x86DoubleDelta +
      BitVec.ofInt 64 (BlsG2Double.X86_64.Callee.delta hasADX stage.callee) := by
  rw [go.pc, calleeAddress, BitVec.add_assoc]
  congr 1
  generalize stage.callee = op
  cases ‹Crypto.BlsG2Double.X86_64.FeatureProfile› with
  | mk fast => cases fast <;> cases op <;> decide +kernel

end Crypto.BlsG2Add.X86_64
