import Proofs.BlsFp12CyclotomicPow.X86ChildRun
import Proofs.BlsFp12CyclotomicPow.X86Return

set_option autoImplicit false
set_option maxRecDepth 11000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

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

theorem Context.modulus {base : Val} {now : Cpu} (c : Invocation base) (ctx : Context c.cpu now) (square : Bool) :
    readWords (byteView now.mem) (constantRegion c.cpu (if square then .squarePool else .multiplyPool)).base =
    BlsFpNeg.modulusWords := by
  let k : Constant := if square then .squarePool else .multiplyPool
  let r := constantRegion c.cpu k
  have room : 48 ≤ r.bytes := by cases square <;> change 48 ≤ 56 <;> decide
  have word (off : Nat) (fit : off + 8 ≤ 48) :
      (byteView now.mem).read64 (r.base + BitVec.ofNat 64 off) =
        (byteView c.cpu.mem).read64 (r.base + BitVec.ofNat 64 off) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells _
    intro j
    apply byteView_cells
    apply ctx.constant c k
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply caller_region_contains_offset _ (c.constantsValid k)
    change off + j.val < r.bytes
    have := j.isLt
    omega
  rw [← c.modulus square]
  change readWords (byteView now.mem) r.base = readWords (byteView c.cpu.mem) r.base
  unfold readWords
  have zero := word 0 (by decide)
  have same0 : (byteView now.mem).read64 r.base = (byteView c.cpu.mem).read64 r.base := by
    simpa using zero
  have same8 : (byteView now.mem).read64 (r.base + 8) = (byteView c.cpu.mem).read64 (r.base + 8) := word 8 (by decide)
  have same16 : (byteView now.mem).read64 (r.base + 16) = (byteView c.cpu.mem).read64 (r.base + 16) := word 16 (by decide)
  have same24 : (byteView now.mem).read64 (r.base + 24) = (byteView c.cpu.mem).read64 (r.base + 24) := word 24 (by decide)
  have same32 : (byteView now.mem).read64 (r.base + 32) = (byteView c.cpu.mem).read64 (r.base + 32) := word 32 (by decide)
  have same40 : (byteView now.mem).read64 (r.base + 40) = (byteView c.cpu.mem).read64 (r.base + 40) := word 40 (by decide)
  rw [same0, same8, same16, same24, same32, same40]

theorem Context.inverse {base : Val} {now : Cpu} (c : Invocation base) (ctx : Context c.cpu now) (square : Bool) :
    now.mem.readSize .q ((constantRegion c.cpu (if square then .squarePool else .multiplyPool)).base + 48#64) =
    BitVec.ofNat 64 BlsFpMul.negInverse := by
  let k : Constant := if square then .squarePool else .multiplyPool
  rw [← c.inverse square]
  apply read64_agree
  intro i
  apply ctx.constant c k
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ (c.constantsValid k)
  have hi := i.isLt
  cases square <;> change 48 + i.val < 56 <;> omega

theorem Context.link {base : Val} {now : Cpu} (c : Invocation base) (ctx : Context c.cpu now) :
    now.mem.readSize .q (link c.cpu).base = c.cpu.mem.readSize .q (link c.cpu).base := by
  apply read64_agree
  intro i
  have hit := caller_region_contains_offset _ c.linkValid i.val i.isLt
  exact ctx.outside _ (fun h => c.stackLink _ ⟨h, hit⟩) (fun h => c.resultLink _ ⟨h, hit⟩)

end Crypto.BlsFp12CyclotomicPow.X86_64
