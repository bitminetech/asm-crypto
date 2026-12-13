import Proofs.BlsFp2MulStandard.X86Step
import Proofs.BlsFp2MulStandard.X86WrapperFrame
import Proofs.BlsFp2MulStandard.EthLibAdapter

namespace Crypto.BlsFp2MulStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (observations)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.HMACSHA256.X86_64 (frame_saved_outside frame_saved_memory)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFp2Mul (coefficientAddress coeffs fieldRegion pairRegion fieldValue coeff_valid coeff_inside read_field_agree)

def afterLeftSum (sha : Bool) (s : Cpu) := resultState sha .leftSum s (captured s)
def afterRightSum (sha : Bool) (s : Cpu) := resultState sha .rightSum s (afterLeftSum sha s)
def afterCross (sha : Bool) (s : Cpu) := resultState sha .cross s (afterRightSum sha s)
def afterLow (sha : Bool) (s : Cpu) := resultState sha .low s (afterCross sha s)
def afterHigh (sha : Bool) (s : Cpu) := resultState sha .high s (afterLow sha s)
def afterCrossMinusLow (sha : Bool) (s : Cpu) := resultState sha .crossMinusLow s (afterHigh sha s)
def afterImaginary (sha : Bool) (s : Cpu) := resultState sha .imaginary s (afterCrossMinusLow sha s)
def afterBody (sha : Bool) (s : Cpu) := resultState sha .real s (afterImaginary sha s)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem captured_inputs {sha : Bool} {base : Val} (c : Invocation sha base) (p : Val)
    (valid : (pairRegion p).Valid) (apart : (stackRegion c.cpu).Disjoint (pairRegion p)) :
    coeffs (byteView (captured c.cpu).mem) p =
      coeffs (byteView c.cpu.mem) p := by
  have words (i : Fin 2) :
      readWords (byteView (captured c.cpu).mem) (coefficientAddress p i) =
        readWords (byteView c.cpu.mem) (coefficientAddress p i) := by
    apply read_field_agree _ (coeff_valid _ valid i)
    intro q inside
    have saved : ¬ (parentSpill c.cpu).Contains q := fun hit =>
      apart q ⟨inside_parent c hit, coeff_inside _ valid i _ inside⟩
    have outside := caller_outside_delta _ (parent_valid c) q saved
    rw [frame_base] at outside
    change (byteView (captured c.cpu).mem).cells q = _
    rw [capture_memory _ c.live]
    have same := frame_saved_outside .entry c.cpu q outside
    rw [frame_saved_memory] at same
    change some (none, (Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6).read q) =
      some (none, c.cpu.mem.read q)
    rw [same]
  have low := words 0
  change readWords (byteView (captured c.cpu).mem) (p + 0#64) =
    readWords (byteView c.cpu.mem) (p + 0#64) at low
  rw [BitVec.add_zero] at low
  exact congrArg₂ Coefficients.mk low (words 1)

structure Body {sha : Bool} {base : Val} (c : Invocation sha base) where
  leftSum : Stage c .leftSum (captured c.cpu) (afterLeftSum sha c.cpu)
  rightSum : Stage c .rightSum (afterLeftSum sha c.cpu) (afterRightSum sha c.cpu)
  cross : Stage c .cross (afterRightSum sha c.cpu) (afterCross sha c.cpu)
  low : Stage c .low (afterCross sha c.cpu) (afterLow sha c.cpu)
  high : Stage c .high (afterLow sha c.cpu) (afterHigh sha c.cpu)
  crossMinusLow : Stage c .crossMinusLow (afterHigh sha c.cpu) (afterCrossMinusLow sha c.cpu)
  imaginary : Stage c .imaginary (afterCrossMinusLow sha c.cpu) (afterImaginary sha c.cpu)
  real : Stage c .real (afterImaginary sha c.cpu) (afterBody sha c.cpu)

structure BodyObservation (sha : Bool) (s : Cpu) (authority : Authority) (events : List Event) : Prop where
  proof : ∃ e0 e1 e2 e3 e4 e5 e6 e7,
    SiteObservation sha .leftSum s (captured s) authority e0 ∧
    SiteObservation sha .rightSum s (afterLeftSum sha s) authority e1 ∧
    SiteObservation sha .cross s (afterRightSum sha s) authority e2 ∧
    SiteObservation sha .low s (afterCross sha s) authority e3 ∧
    SiteObservation sha .high s (afterLow sha s) authority e4 ∧
    SiteObservation sha .crossMinusLow s (afterHigh sha s) authority e5 ∧
    SiteObservation sha .imaginary s (afterCrossMinusLow sha s) authority e6 ∧
    SiteObservation sha .real s (afterImaginary sha s) authority e7 ∧
    events = ((((((((observations capture s ++ e0) ++ e1) ++ e2) ++ e3) ++ e4) ++ e5) ++ e6) ++ e7)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 9000000 in
theorem run_body {sha : Bool} {base : Val} (c : Invocation sha base) :
    ∃ events, Path sha c.cpu c.authority c.cpu events (afterBody sha c.cpu) ∧
      Nonempty (Body c) ∧ BodyObservation sha c.cpu c.authority events := by
  have route0 := enter_wrapper c
  have left := captured_inputs c (layout c.cpu).left c.leftValid c.stackLeft
  have right := captured_inputs c (layout c.cpu).right c.rightValid c.stackRight
  have leftCanonical := c.leftCanonical
  have rightCanonical := c.rightCanonical
  change (coeffs (byteView c.cpu.mem) (layout c.cpu).left).canonical at leftCanonical
  change (coeffs (byteView c.cpu.mem) (layout c.cpu).right).canonical at rightCanonical
  rw [← left] at leftCanonical
  rw [← right] at rightCanonical
  have init := inputs_initialized (l := layout c.cpu) (m := byteView (captured c.cpu).mem)
    (by simpa [memoryValues, Crypto.BlsFp2MulStandard.address, fieldValue, coeffs] using leftCanonical.1)
    leftCanonical.2
    (by simpa [memoryValues, Crypto.BlsFp2MulStandard.address, fieldValue, coeffs] using rightCanonical.1)
    rightCanonical.2
  have bounds {st : Cpu} {slots : List Slot} (known : Initialized (layout c.cpu) (byteView st.mem) slots)
      (site : Site) (a : site.arguments.left ∈ slots) (b : site.arguments.right ∈ slots) :
      memoryValues (layout c.cpu) (byteView st.mem) site.arguments.left < modulus ∧
      memoryValues (layout c.cpu) (byteView st.mem) site.arguments.right < modulus :=
    ⟨(known _ a).2, (known _ b).2⟩
  have storage := layout_storage c
  have running : (captured c.cpu).ms = none := capture_live _ c.live
  have pc : (captured c.cpu).rip = c.cpu.rip + BitVec.ofNat 64 (prepareOffset .leftSum) := capture_pc _ c.live
  obtain ⟨_, path0, ⟨leftSum⟩, obs0⟩ := one_stage c route0 .leftSum (pointers_captured _ c.live) pc running
    (bounds init .leftSum (by decide) (by decide))
  have route1 := route0.append path0
  have known1 := init.step storage leftSum.scalar
  obtain ⟨_, path1, ⟨rightSum⟩, obs1⟩ := one_stage c route1 .rightSum leftSum.pointers leftSum.pc leftSum.live
    (bounds known1 .rightSum (by decide) (by decide))
  have route2 := route1.append path1
  have known2 := known1.step storage rightSum.scalar
  obtain ⟨_, path2, ⟨cross⟩, obs2⟩ := one_stage c route2 .cross rightSum.pointers rightSum.pc rightSum.live
    (bounds known2 .cross (by decide) (by decide))
  have route3 := route2.append path2
  have known3 := known2.step storage cross.scalar
  obtain ⟨_, path3, ⟨low⟩, obs3⟩ := one_stage c route3 .low cross.pointers cross.pc cross.live
    (bounds known3 .low (by decide) (by decide))
  have route4 := route3.append path3
  have known4 := known3.step storage low.scalar
  obtain ⟨_, path4, ⟨high⟩, obs4⟩ := one_stage c route4 .high low.pointers low.pc low.live
    (bounds known4 .high (by decide) (by decide))
  have route5 := route4.append path4
  have known5 := known4.step storage high.scalar
  obtain ⟨_, path5, ⟨crossMinusLow⟩, obs5⟩ := one_stage c route5 .crossMinusLow high.pointers high.pc high.live
    (bounds known5 .crossMinusLow (by decide) (by decide))
  have route6 := route5.append path5
  have known6 := known5.step storage crossMinusLow.scalar
  obtain ⟨_, path6, ⟨imaginary⟩, obs6⟩ := one_stage c route6 .imaginary crossMinusLow.pointers crossMinusLow.pc crossMinusLow.live
    (bounds known6 .imaginary (by decide) (by decide))
  have route7 := route6.append path6
  have known7 := known6.step storage imaginary.scalar
  obtain ⟨_, path7, ⟨real⟩, obs7⟩ := one_stage c route7 .real imaginary.pointers imaginary.pc imaginary.live
    (bounds known7 .real (by decide) (by decide))
  have route8 := route7.append path7
  exact ⟨_, route8, ⟨⟨leftSum, rightSum, cross, low, high, crossMinusLow, imaginary, real⟩⟩,
    ⟨_, _, _, _, _, _, _, _, obs0, obs1, obs2, obs3, obs4, obs5, obs6, obs7, rfl⟩⟩

theorem body_value {sha : Bool} {base : Val} (c : Invocation sha base) (body : Body c) :
    (coeffs (byteView (afterBody sha c.cpu).mem) (layout c.cpu).destination).values =
      ethlibReference (coeffs (byteView c.cpu.mem) (layout c.cpu).left).bytes
        (coeffs (byteView c.cpu.mem) (layout c.cpu).right).bytes := by
  let init := byteView (captured c.cpu).mem
  let out := byteView (afterBody sha c.cpu).mem
  let l := layout c.cpu
  have run : ScalarSchedule l (childSpill c.cpu) sites init out :=
    .next body.leftSum.scalar (.next body.rightSum.scalar (.next body.cross.scalar (.next body.low.scalar (.next body.high.scalar (.next body.crossMinusLow.scalar (.next body.imaginary.scalar (.next body.real.scalar (.done _))))))))
  have observed := scheduled_result (layout_storage c) run
  have left := captured_inputs c (layout c.cpu).left c.leftValid c.stackLeft
  have right := captured_inputs c (layout c.cpu).right c.rightValid c.stackRight
  have initialLeft (i : Fin 2) :
      memoryValues l init (.left (48 * i.val)) =
        EthLib.Base.ByteOrder.ofLE (if i = 0 then (coeffs (byteView c.cpu.mem) l.left).bytes.c0
          else (coeffs (byteView c.cpu.mem) l.left).bytes.c1) := by
    fin_cases i
    · have h := congrArg Coefficients.c0 left
      simpa [memoryValues, Crypto.BlsFp2MulStandard.address, fieldValue, coeffs, Crypto.BlsFp2Add.Coefficients.bytes,
        Crypto.BlsFpNeg.ofLE_words, init, l] using congrArg Words.value h
    · have h := congrArg Coefficients.c1 left
      simpa [memoryValues, Crypto.BlsFp2MulStandard.address, fieldValue, coeffs, Crypto.BlsFp2Add.Coefficients.bytes,
        Crypto.BlsFpNeg.ofLE_words, init, l] using congrArg Words.value h
  have initialRight (i : Fin 2) :
      memoryValues l init (.right (48 * i.val)) =
        EthLib.Base.ByteOrder.ofLE (if i = 0 then (coeffs (byteView c.cpu.mem) l.right).bytes.c0
          else (coeffs (byteView c.cpu.mem) l.right).bytes.c1) := by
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

end Crypto.BlsFp2MulStandard.X86_64
