import Proofs.BlsFp12CyclotomicPow.RISCVReplay
import Proofs.BlsFp12CyclotomicPow.ARMValues

set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxRecDepth 16000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.BlsFp12Mul (element isCanonical coefficientAt coefficient_valid coefficient_inside fp6_bytes_agree)
open Crypto.BlsFp12CyclotomicPow.ARM64 (element_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

structure Context (start now : CPU) : Prop where
  outside : ∀ p, ¬(stack start).Contains p → ¬(resultRegion start).Contains p → now.mem.cells p = start.mem.cells p
  saved : ∀ p, (savedArea start).Contains p → now.mem.cells p = (savedMemory start).cells p
  permissions : ∀ p, now.mem.perm p = start.mem.perm p
  grants : ∀ a : Access, a.permitted start.mem = true → a.permitted now.mem = true

theorem Context.keep {start before after : CPU} (ctx : Context start before) {events : List (List Access)}
    (run : Path start before events after)
    (outside : ∀ p, ¬(stack start).Contains p → ¬(resultRegion start).Contains p → after.mem.cells p = before.mem.cells p)
    (saved : ∀ p, (savedArea start).Contains p → after.mem.cells p = before.mem.cells p) :
    Context start after :=
  ⟨fun p a b => (outside p a b).trans (ctx.outside p a b),
    fun p h => (saved p h).trans (ctx.saved p h),
    fun p => (run.permissions p).trans (ctx.permissions p),
    fun a h => run.granted a (ctx.grants a h)⟩

theorem Context.of_mem_eq {start before after : CPU} (ctx : Context start before) (eq : after.mem = before.mem) :
    Context start after :=
  ⟨fun p a b => by rw [eq]; exact ctx.outside p a b,
   fun p h => by rw [eq]; exact ctx.saved p h,
   fun p => by rw [eq]; exact ctx.permissions p,
   fun a h => by rw [eq]; exact ctx.grants a h⟩

theorem Context.placed {base : Addr} {s : CPU} (c : Invocation base) (ctx : Context c.cpu s) :
    Placed c.cpu s := by
  refine ⟨?_, ?_, ?_, c.placed.even⟩
  · intro i j fits
    let p := i.address c.cpu + BitVec.ofNat 64 j
    have h : (text c.cpu i).Contains p :=
      caller_region_contains_offset _ (c.codeValid i) j (by change j < byteLength i.bytes + 2; omega)
    have same := ctx.outside p (fun hst => c.stackCode i p ⟨hst, h⟩) (fun hres => c.resultCode i p ⟨hres, h⟩)
    change UInt8.ofBitVec (s.mem.read8 p) = _
    rw [read8_of_cell _ same]
    exact c.placed.image i j fits
  · intro i
    simp only [Arm64.Memory.canExec, allPerm_eq_of_perm ctx.permissions (·.x)]
    exact c.placed.execute i
  · intro rotate j fits
    let i := Image.multiply (BlsFp12MulStandard.RISCV64.fetchImage rotate)
    have bound : j < 2 := by cases rotate <;> exact fits
    let p := i.address c.cpu + BitVec.ofNat 64 (byteLength i.bytes + j)
    have h : (text c.cpu i).Contains p :=
      caller_region_contains_offset _ (c.codeValid i) _ (by change _ < byteLength i.bytes + 2; omega)
    have same := ctx.outside p (fun hst => c.stackCode i p ⟨hst, h⟩) (fun hres => c.resultCode i p ⟨hres, h⟩)
    exact (read8_of_cell _ same).trans (c.placed.suffix rotate j fits)

theorem Context.base_mem {base : Addr} {s : CPU} (c : Invocation base) (ctx : Context c.cpu s)
    (p : Addr) (hit : (baseRegion c.cpu).Contains p) : s.mem.cells p = c.cpu.mem.cells p :=
  ctx.outside p (fun h => c.stackBase p ⟨h, hit⟩) (fun h => c.resultBase p ⟨h, hit⟩)

theorem Context.baseValue {base : Addr} {s : CPU} (c : Invocation base) (ctx : Context c.cpu s) :
    element s.mem (baseRegion c.cpu).base = element c.cpu.mem (baseRegion c.cpu).base :=
  element_agree c.baseValid (ctx.base_mem c)

theorem Context.baseCanonical {base : Addr} {s : CPU} (c : Invocation base) (ctx : Context c.cpu s) :
    isCanonical s.mem (baseRegion c.cpu).base := by
  intro i
  have same := fp6_bytes_agree _ _ (coefficient_valid c.baseValid i)
    (fun p h => ctx.base_mem c p (coefficient_inside c.baseValid i p h))
  change BlsFp6Neg.readFp6 s.mem (coefficientAt (baseRegion c.cpu).base i) = _ at same
  rw [same]
  exact c.baseCanonical i

theorem Context.constant {base : Addr} {s : CPU} (c : Invocation base) (ctx : Context c.cpu s)
    (k : Constant) (p : Addr) (hit : (constantRegion c.cpu k).Contains p) : s.mem.cells p = c.cpu.mem.cells p :=
  ctx.outside p (fun h => c.stackConstants k p ⟨h, hit⟩) (fun h => c.resultConstants k p ⟨h, hit⟩)

theorem Context.modulus {base : Addr} {now : CPU} (c : Invocation base) (ctx : Context c.cpu now) (square : Bool) (op : BlsFp2MulStandard.Operation) :
    readWords now.mem (constantRegion c.cpu (if square then .squarePool op else .multiplyPool op)).base =
      BlsFpNeg.modulusWords := by
  let k : Constant := if square then .squarePool op else .multiplyPool op
  let r := constantRegion c.cpu k
  have room : 48 ≤ r.bytes := by cases square <;> cases op <;> first | exact Nat.le_refl _ | exact (by decide : 48 ≤ 56)
  have word (off : Nat) (fit : off + 8 ≤ 48) :
      now.mem.read64 (r.base + BitVec.ofNat 64 off) =
        c.cpu.mem.read64 (r.base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells _
    intro j
    apply ctx.constant c k
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply caller_region_contains_offset _ (c.constantsValid k)
    change off + j.val < r.bytes
    have := j.isLt
    omega
  rw [← c.modulus square op]
  change readWords now.mem r.base = readWords c.cpu.mem r.base
  unfold readWords
  have zero := word 0 (by decide)
  have same0 : now.mem.read64 r.base = c.cpu.mem.read64 r.base := by simpa using zero
  have same8 : now.mem.read64 (r.base + 8) = c.cpu.mem.read64 (r.base + 8) := word 8 (by decide)
  have same16 : now.mem.read64 (r.base + 16) = c.cpu.mem.read64 (r.base + 16) := word 16 (by decide)
  have same24 : now.mem.read64 (r.base + 24) = c.cpu.mem.read64 (r.base + 24) := word 24 (by decide)
  have same32 : now.mem.read64 (r.base + 32) = c.cpu.mem.read64 (r.base + 32) := word 32 (by decide)
  have same40 : now.mem.read64 (r.base + 40) = c.cpu.mem.read64 (r.base + 40) := word 40 (by decide)
  rw [same0, same8, same16, same24, same32, same40]

theorem Context.inverse {base : Addr} {now : CPU} (c : Invocation base) (ctx : Context c.cpu now) (square : Bool) :
    now.mem.read64 ((constantRegion c.cpu (if square then .squarePool .multiply else .multiplyPool .multiply)).base + 48#64) =
    BitVec.ofNat 64 BlsFpMul.negInverse := by
  let k : Constant := if square then .squarePool .multiply else .multiplyPool .multiply
  rw [← c.inverse square]
  apply read64_eq_of_cells
  intro i
  apply ctx.constant c k
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ (c.constantsValid k)
  have hi := i.isLt
  cases square <;> change 48 + i.val < 56 <;> omega

end Crypto.BlsFp12CyclotomicPow.RISCV64
