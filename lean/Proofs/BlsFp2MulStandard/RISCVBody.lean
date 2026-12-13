import Proofs.BlsFp2MulStandard.RISCVStep
import Proofs.BlsFp2MulStandard.EthLibAdapter
import Proofs.BlsFp2MulStandard.RISCVWrapperFrame

namespace Crypto.BlsFp2MulStandard.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (runDecoded observations)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsFp2Mul (coeffs pairRegion fieldRegion read_field_agree coefficientAddress coeff_valid coeff_inside)
open Crypto.Baseline (Region)

def capturedState (s : CPU) := runDecoded capture s
def afterLeftSum (s : CPU) := resultState .leftSum (capturedState s)
def afterRightSum (s : CPU) := resultState .rightSum (afterLeftSum s)
def afterCross (s : CPU) := resultState .cross (afterRightSum s)
def afterLow (s : CPU) := resultState .low (afterCross s)
def afterHigh (s : CPU) := resultState .high (afterLow s)
def afterCrossMinusLow (s : CPU) := resultState .crossMinusLow (afterHigh s)
def afterImaginary (s : CPU) := resultState .imaginary (afterCrossMinusLow s)
def afterBody (s : CPU) := resultState .real (afterImaginary s)

def bodyEvents (s : CPU) :=
  ((((((((observations capture s ++ siteEvents .leftSum (capturedState s)) ++ siteEvents .rightSum (afterLeftSum s)) ++ siteEvents .cross (afterRightSum s)) ++ siteEvents .low (afterCross s)) ++ siteEvents .high (afterLow s)) ++ siteEvents .crossMinusLow (afterHigh s)) ++ siteEvents .imaginary (afterCrossMinusLow s)) ++ siteEvents .real (afterImaginary s))

def parentSpill (s : CPU) : Region := slice (stack s) 272 32

theorem frame_base (s : CPU) : (parentSpill s).base = savedBase s := by
  change s.reg 2 - 304#64 + 272#64 = s.reg 2 - 32#64
  bv_omega

theorem parent_valid {base : Addr} (c : Invocation base) : (parentSpill c.cpu).Valid :=
  slice_valid _ _ _ c.stackValid (by change 272+32 ≤ 304; decide) (by decide)

theorem inside_parent {base : Addr} (c : Invocation base) {p : Addr} :
    (parentSpill c.cpu).Contains p → (stack c.cpu).Contains p :=
  slice_inside _ _ _ c.stackValid (by change 272+32 ≤ 304; decide) (by decide) _

theorem child_does_not_touch_parent {base : Addr} (c : Invocation base) (p : Addr)
    (saved : (parentSpill c.cpu).Contains p) : ¬(childSpill c.cpu).Contains p := by
  intro hit
  apply slices_disjoint (stack c.cpu) 0 80 272 32 c.stackValid (by decide)
    (by change 272+32 ≤ 304; decide) (by decide) (by decide) p
  exact ⟨hit, saved⟩

theorem captured_inputs {base : Addr} (c : Invocation base) (p : Addr)
    (valid : (pairRegion p).Valid) (apart : (stack c.cpu).Disjoint (pairRegion p)) :
    coeffs (runDecoded capture c.cpu).mem p = coeffs c.cpu.mem p := by
  have low (i : Fin 2) : readWords (runDecoded capture c.cpu).mem (coefficientAddress p i) =
      readWords c.cpu.mem (coefficientAddress p i) := by
    apply read_field_agree _ (coeff_valid _ valid i)
    intro q inside
    have saved : ¬ (parentSpill c.cpu).Contains q := fun hit =>
      apart q ⟨inside_parent c hit, coeff_inside _ valid i _ inside⟩
    have outside := caller_outside_delta _ (parent_valid c) q saved
    rw [frame_base] at outside
    change (runDecoded capture c.cpu).mem.cells q = _
    rw [(captured c.cpu).memory, spillMemory]
    exact writeWords_outside _ _ _ _ _ outside
  have first : readWords (runDecoded capture c.cpu).mem p = readWords c.cpu.mem p := by
    simpa [coefficientAddress] using low 0
  exact congrArg₂ Coefficients.mk first (low 1)

structure Body {base : Addr} (c : Invocation base) where
  leftSum : Stage c .leftSum (capturedState c.cpu) (afterLeftSum c.cpu)
  rightSum : Stage c .rightSum (afterLeftSum c.cpu) (afterRightSum c.cpu)
  cross : Stage c .cross (afterRightSum c.cpu) (afterCross c.cpu)
  low : Stage c .low (afterCross c.cpu) (afterLow c.cpu)
  high : Stage c .high (afterLow c.cpu) (afterHigh c.cpu)
  crossMinusLow : Stage c .crossMinusLow (afterHigh c.cpu) (afterCrossMinusLow c.cpu)
  imaginary : Stage c .imaginary (afterCrossMinusLow c.cpu) (afterImaginary c.cpu)
  real : Stage c .real (afterImaginary c.cpu) (afterBody c.cpu)

attribute [local irreducible] resultState

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
theorem run_body {base : Addr} (c : Invocation base) :
    Path c.cpu c.cpu (bodyEvents c.cpu) (afterBody c.cpu) ∧ Nonempty (Body c) := by
  have origin := enter_wrapper c.cpu c.placed c.grants
  have left := captured_inputs c (layout c.cpu).left c.leftValid c.stackSepLeft
  have right := captured_inputs c (layout c.cpu).right c.rightValid c.stackSepRight
  have leftCanonical : (coeffs c.cpu.mem (layout c.cpu).left).canonical := c.leftCanonical
  have rightCanonical : (coeffs c.cpu.mem (layout c.cpu).right).canonical := c.rightCanonical
  rw [← left] at leftCanonical
  rw [← right] at rightCanonical
  have init := inputs_initialized (l := layout c.cpu) (m := (capturedState c.cpu).mem)
    (by simpa only [memoryValues, Crypto.BlsFp2MulStandard.address, fieldValue, coeffs, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using leftCanonical.1)
    leftCanonical.2
    (by simpa only [memoryValues, Crypto.BlsFp2MulStandard.address, fieldValue, coeffs, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using rightCanonical.1)
    rightCanonical.2
  have bounds {st : CPU} {slots : List Slot} (known : Initialized (layout c.cpu) st.mem slots)
      (site : Site) (a : site.arguments.left ∈ slots) (b : site.arguments.right ∈ slots) :
      memoryValues (layout c.cpu) st.mem site.arguments.left < BlsFpNeg.modulus ∧
      memoryValues (layout c.cpu) st.mem site.arguments.right < BlsFpNeg.modulus :=
    ⟨(known _ a).2, (known _ b).2⟩
  have ptrs := capture_pointers c.cpu
  have pc := (captured c.cpu).pc
  have storage := layout_storage c
  obtain ⟨pathleftSum, ⟨leftSum⟩⟩ := one_stage c origin .leftSum ptrs pc
    (bounds init .leftSum (by decide) (by decide)).1 (bounds init .leftSum (by decide) (by decide)).2
  have preleftSum := origin.append pathleftSum
  have initleftSum := init.step storage leftSum.scalar
  obtain ⟨pathrightSum, ⟨rightSum⟩⟩ := one_stage c preleftSum .rightSum leftSum.pointers leftSum.pc
    (bounds initleftSum .rightSum (by decide) (by decide)).1 (bounds initleftSum .rightSum (by decide) (by decide)).2
  have prerightSum := preleftSum.append pathrightSum
  have initrightSum := initleftSum.step storage rightSum.scalar
  obtain ⟨pathcross, ⟨cross⟩⟩ := one_stage c prerightSum .cross rightSum.pointers rightSum.pc
    (bounds initrightSum .cross (by decide) (by decide)).1 (bounds initrightSum .cross (by decide) (by decide)).2
  have precross := prerightSum.append pathcross
  have initcross := initrightSum.step storage cross.scalar
  obtain ⟨pathlow, ⟨low⟩⟩ := one_stage c precross .low cross.pointers cross.pc
    (bounds initcross .low (by decide) (by decide)).1 (bounds initcross .low (by decide) (by decide)).2
  have prelow := precross.append pathlow
  have initlow := initcross.step storage low.scalar
  obtain ⟨pathhigh, ⟨high⟩⟩ := one_stage c prelow .high low.pointers low.pc
    (bounds initlow .high (by decide) (by decide)).1 (bounds initlow .high (by decide) (by decide)).2
  have prehigh := prelow.append pathhigh
  have inithigh := initlow.step storage high.scalar
  obtain ⟨pathcrossMinusLow, ⟨crossMinusLow⟩⟩ := one_stage c prehigh .crossMinusLow high.pointers high.pc
    (bounds inithigh .crossMinusLow (by decide) (by decide)).1 (bounds inithigh .crossMinusLow (by decide) (by decide)).2
  have precrossMinusLow := prehigh.append pathcrossMinusLow
  have initcrossMinusLow := inithigh.step storage crossMinusLow.scalar
  obtain ⟨pathimaginary, ⟨imaginary⟩⟩ := one_stage c precrossMinusLow .imaginary crossMinusLow.pointers crossMinusLow.pc
    (bounds initcrossMinusLow .imaginary (by decide) (by decide)).1 (bounds initcrossMinusLow .imaginary (by decide) (by decide)).2
  have preimaginary := precrossMinusLow.append pathimaginary
  have initimaginary := initcrossMinusLow.step storage imaginary.scalar
  obtain ⟨pathreal, ⟨real⟩⟩ := one_stage c preimaginary .real imaginary.pointers imaginary.pc
    (bounds initimaginary .real (by decide) (by decide)).1 (bounds initimaginary .real (by decide) (by decide)).2
  have prereal := preimaginary.append pathreal
  exact ⟨prereal, ⟨⟨leftSum, rightSum, cross, low, high, crossMinusLow, imaginary, real⟩⟩⟩

theorem body_value {base : Addr} (c : Invocation base) (body : Body c) :
    (coeffs (afterBody c.cpu).mem (layout c.cpu).destination).values =
      ethlibReference (coeffs c.cpu.mem (layout c.cpu).left).bytes
        (coeffs c.cpu.mem (layout c.cpu).right).bytes := by
  let init := (capturedState c.cpu).mem
  let out := (afterBody c.cpu).mem
  let l := layout c.cpu
  have run : ScalarSchedule l (childSpill c.cpu) sites init out :=
    .next body.leftSum.scalar (.next body.rightSum.scalar (.next body.cross.scalar (.next body.low.scalar (.next body.high.scalar (.next body.crossMinusLow.scalar (.next body.imaginary.scalar (.next body.real.scalar (.done _))))))))
  have observed := scheduled_result (layout_storage c) run
  have left := captured_inputs c (layout c.cpu).left c.leftValid c.stackSepLeft
  have right := captured_inputs c (layout c.cpu).right c.rightValid c.stackSepRight
  have initialLeft (i : Fin 2) :
      memoryValues l init (.left (48 * i.val)) =
        EthLib.Base.ByteOrder.ofLE (if i = 0 then (coeffs c.cpu.mem l.left).bytes.c0
          else (coeffs c.cpu.mem l.left).bytes.c1) := by
    fin_cases i
    · have h := congrArg Coefficients.c0 left
      simpa [memoryValues, Crypto.BlsFp2MulStandard.address, fieldValue, coeffs, Crypto.BlsFp2Add.Coefficients.bytes,
        Crypto.BlsFpNeg.ofLE_words, init, l] using congrArg Words.value h
    · have h := congrArg Coefficients.c1 left
      simpa [memoryValues, Crypto.BlsFp2MulStandard.address, fieldValue, coeffs, Crypto.BlsFp2Add.Coefficients.bytes,
        Crypto.BlsFpNeg.ofLE_words, init, l] using congrArg Words.value h
  have initialRight (i : Fin 2) :
      memoryValues l init (.right (48 * i.val)) =
        EthLib.Base.ByteOrder.ofLE (if i = 0 then (coeffs c.cpu.mem l.right).bytes.c0
          else (coeffs c.cpu.mem l.right).bytes.c1) := by
    fin_cases i
    · have h := congrArg Coefficients.c0 right
      simpa [memoryValues, Crypto.BlsFp2MulStandard.address, fieldValue, coeffs, Crypto.BlsFp2Add.Coefficients.bytes,
        Crypto.BlsFpNeg.ofLE_words, init, l] using congrArg Words.value h
    · have h := congrArg Coefficients.c1 right
      simpa [memoryValues, Crypto.BlsFp2MulStandard.address, fieldValue, coeffs, Crypto.BlsFp2Add.Coefficients.bytes,
        Crypto.BlsFpNeg.ofLE_words, init, l] using congrArg Words.value h
  have arithmetic := arithmeticResult_ethlib (memoryValues l init) _ _
    (by simpa only [if_pos rfl] using initialLeft 0)
    (by simpa only [if_neg (by decide : (1 : Fin 2) ≠ 0)] using initialLeft 1)
    (by simpa only [if_pos rfl] using initialRight 0)
    (by simpa only [if_neg (by decide : (1 : Fin 2) ≠ 0)] using initialRight 1)
    (by simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using c.leftCanonical.1)
    (by simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using c.leftCanonical.2)
    (by simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using c.rightCanonical.1)
    (by simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using c.rightCanonical.2)
  simpa only [memoryValues, Crypto.BlsFp2MulStandard.address, BitVec.add_zero] using observed.trans arithmetic


end Crypto.BlsFp2MulStandard.RISCV64
