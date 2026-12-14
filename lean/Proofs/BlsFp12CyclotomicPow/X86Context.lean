import Proofs.BlsFp12CyclotomicPow.ARMValues
import Proofs.BlsFp12CyclotomicPow.X86Return

set_option autoImplicit false
set_option maxRecDepth 11000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12CyclotomicPow.ARM64 (element_agree)
open Crypto.BlsFp12Mul (element isCanonical coefficientAt coefficient_valid coefficient_inside fp6_bytes_agree)
open Crypto.BlsFp6Neg (readFp6)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul.ARM64 (wordRegion readWords_of_cells)

structure Context (start now : Cpu) : Prop where
  outside : ∀ p, ¬(stack start).Contains p → ¬(resultRegion start).Contains p → now.mem.read p = start.mem.read p
  saved : ∀ p, (savedArea start).Contains p → now.mem.read p = (Crypto.HMACSHA256.X86_64.pushedMemory start 6).read p

theorem Context.keep {start before after : Cpu} (ctx : Context start before)
    (outside : ∀ p, ¬(stack start).Contains p → ¬(resultRegion start).Contains p → after.mem.read p = before.mem.read p)
    (saved : ∀ p, (savedArea start).Contains p → after.mem.read p = before.mem.read p) :
    Context start after :=
  ⟨fun p x y => (outside p x y).trans (ctx.outside p x y), fun p h => (saved p h).trans (ctx.saved p h)⟩

theorem Context.of_mem_eq {start before after : Cpu} (ctx : Context start before) (same : after.mem = before.mem) :
    Context start after := ⟨fun p a b => by rw [same]; exact ctx.outside p a b,
      fun p h => by rw [same]; exact ctx.saved p h⟩

theorem initialContext {base : Val} (c : Invocation base) (curr : Cpu)
    (mem : curr.mem = Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6) : Context c.cpu curr := by
  refine ⟨?_, ?_⟩
  · intro p stack _
    rw [mem]
    exact pushed_outside c p (fun h => stack (savedArea_inside c p h))
  · intro p _
    rw [mem]

theorem Context.placed {base : Val} {now : Cpu} (c : Invocation base) (ctx : Context c.cpu now) :
    Placed c.cpu now c.authority := by
  refine ⟨?_, c.placed.execute⟩
  intro i j inside
  let p := i.address c.cpu + BitVec.ofNat 64 j
  have textByte : (text c.cpu i).Contains p := caller_region_contains_offset _ (c.codeValid i) j inside
  have same := ctx.outside p (fun hit => c.stackCode i p ⟨hit, textByte⟩)
    (fun hit => c.resultCode i p ⟨hit, textByte⟩)
  exact (congrArg UInt8.ofBitVec same).trans (c.placed.image i j inside)

theorem byteView_cells {m n : Mem} {p : Val} (same : m.read p = n.read p) :
    (byteView m).cells p = (byteView n).cells p := by simp only [byteView, Arm64.Memory.ofFn, same]

theorem inputProtected {base : Val} {now : Cpu} (c : Invocation base) (ctx : Context c.cpu now) :
    ∀ p, (baseRegion c.cpu).Contains p → (byteView now.mem).cells p = (byteView c.cpu.mem).cells p := by
  intro p hit
  exact byteView_cells (ctx.outside p (fun h => c.stackBase p ⟨h, hit⟩) (fun h => c.resultBase p ⟨h, hit⟩))

theorem Context.baseValue {base : Val} {now : Cpu} (c : Invocation base) (ctx : Context c.cpu now) :
    element (byteView now.mem) (baseRegion c.cpu).base = element (byteView c.cpu.mem) (baseRegion c.cpu).base :=
  element_agree c.baseValid (inputProtected c ctx)

theorem Context.baseCanonical {base : Val} {now : Cpu} (c : Invocation base) (ctx : Context c.cpu now) :
    isCanonical (byteView now.mem) (baseRegion c.cpu).base := by
  intro i
  have coeff := fp6_bytes_agree _ _ (coefficient_valid c.baseValid i)
    (fun p h => inputProtected c ctx p (coefficient_inside c.baseValid i p h))
  change readFp6 (byteView now.mem) (coefficientAt (baseRegion c.cpu).base i) = _ at coeff
  rw [coeff]
  exact c.baseCanonical i

theorem Context.constant {base : Val} {now : Cpu} (c : Invocation base) (ctx : Context c.cpu now) (k : Constant)
    (p : Val) (h : (constantRegion c.cpu k).Contains p) : now.mem.read p = c.cpu.mem.read p :=
  ctx.outside p (fun hit => c.stackConstants k p ⟨hit, h⟩) (fun hit => c.resultConstants k p ⟨hit, h⟩)

theorem Context.limbs {base : Val} {now : Cpu} (c : Invocation base) (ctx : Context c.cpu now)
    (k : Constant) (room : 48 ≤ (constantRegion c.cpu k).bytes) :
    BlsFpMul.X86_64.readLimbs now.mem (constantRegion c.cpu k).base =
      BlsFpMul.X86_64.readLimbs c.cpu.mem (constantRegion c.cpu k).base := by
  have word (j : Nat) (fit : j+8 ≤ 48) :
      now.mem.readSize .q ((constantRegion c.cpu k).base + BitVec.ofNat 64 j) =
      c.cpu.mem.readSize .q ((constantRegion c.cpu k).base + BitVec.ofNat 64 j) := by
    apply read64_agree
    intro i
    apply ctx.constant c k
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.constantsValid k) _ (by omega)
  have fst := word 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at fst
  unfold BlsFpMul.X86_64.readLimbs
  rw [fst, word 8 (by decide), word 16 (by decide), word 24 (by decide), word 32 (by decide), word 40 (by decide)]

private theorem multiply_width (s : Cpu) (sq : Bool) :
    (constantRegion s (if sq then .squarePool .multiply else .multiplyPool .multiply)).bytes = 56 := by
  cases sq <;>
    simp only [constantRegion,BlsFp12CyclotomicSquareStandard.X86_64.arithmeticPool,
      BlsFp12MulStandard.X86_64.arithmeticPool,BlsFp6MulStandard.X86_64.arithmeticPool,
      BlsFp2MulStandard.X86_64.poolRegion, Bool.false_eq_true, if_false, if_true]
  all_goals split <;> rfl

theorem Context.modulus {base : Val} {now : Cpu} (c : Invocation base) (ctx : Context c.cpu now)
    (square : Bool) (op : BlsFp2MulStandard.Operation) :
    BlsFpMul.X86_64.readLimbs now.mem
      (constantRegion c.cpu (if square then .squarePool op else .multiplyPool op)).base =
      BlsFpNeg.modulusWords := by
  rw [ctx.limbs c _ (by cases square <;> cases op <;> first | exact le_refl _ | exact (by rw [multiply_width]; decide))]
  exact c.modulus square op

theorem Context.localMatch {base : Val} {now : Cpu} (c : Invocation base) (ctx : Context c.cpu now)
    (op : BlsFp12MulStandard.X86_64.LocalPool) :
    BlsFpMul.X86_64.readLimbs now.mem (constantRegion c.cpu (.localPool op)).base = BlsFpNeg.modulusWords := by
  rw [ctx.limbs c _ (by cases op <;> try (rename_i b; cases b) <;> exact le_refl _)]
  exact c.localMatch op

theorem Context.inverse {base : Val} {now : Cpu} (c : Invocation base) (ctx : Context c.cpu now) (square : Bool) :
    now.mem.readSize .q ((constantRegion c.cpu (if square then .squarePool .multiply else .multiplyPool .multiply)).base + 48#64) =
    BitVec.ofNat 64 BlsFpMul.negInverse := by
  let k : Constant := if square then .squarePool .multiply else .multiplyPool .multiply
  rw [← c.inverse square]
  apply read64_agree
  intro i
  apply ctx.constant c k
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ (c.constantsValid k)
  have hi := i.isLt
  rw [multiply_width]; omega

theorem Context.link {base : Val} {now : Cpu} (c : Invocation base) (ctx : Context c.cpu now) :
    now.mem.readSize .q (link c.cpu).base = c.cpu.mem.readSize .q (link c.cpu).base := by
  apply read64_agree
  intro i
  have hit := caller_region_contains_offset _ c.linkValid i.val i.isLt
  exact ctx.outside _ (fun h => c.stackLink _ ⟨h, hit⟩) (fun h => c.resultLink _ ⟨h, hit⟩)

end Crypto.BlsFp12CyclotomicPow.X86_64
