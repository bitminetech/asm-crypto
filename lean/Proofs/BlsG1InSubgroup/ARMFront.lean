import Proofs.BlsG1InSubgroup.ARMScalarTwice
import Proofs.BlsG1InSubgroup.ARMReleaseResult

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpSub.ARM64 (Reads)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.BlsG1Double (pointValue point_value decode_coordinates decode readPoint onCurve)
open Crypto.HMACSHA256.ARM64 (frameMem decodedEvents writeWords_outside)
open EthLib.Cryptography.Bls (Fp G1)

structure InitialResources (base : Word) (s : State) : Prop where
  pc : s.pc = base
  loaded : (wrapperImageAt base .wrapper).CodeLoaded s.mem
  live : s.status = .Running
  aligned : s.spAligned = true
  stackValid : (fullStack s).Valid
  stackRead : ∀ a, (fullStack s).Contains a → s.mem.canRead a 1 = true
  stackWrite : ∀ a, (fullStack s).Contains a → s.mem.canWrite a 1 = true
  resultValid : (resultRegion s).Valid
  resultStack : (resultRegion s).Disjoint (fullStack s)
  resultWrite : s.mem.canWrite (s.readReg64 .x1) 8 = true
  canonical : BlsG1Neg.Valid (readPoint s.mem (s.readReg64 .x0))
  curve : onCurve (inputPoint s)
  scalar : ScalarAuthority base s (wrapperCaptured s)
  compare : FieldPlanContext base s (wrapperCaptured s)
  doubleAway : ∀ op, (fullStack s).Disjoint
    (BlsG1Double.Standard.ARM64.constantPool
      (BlsG1Mul.ARM64.Standard.doubleBase (scalarBase base)) op)
  beta : Crypto.BlsFp2Mul.fieldValue (wrapperCaptured s).mem (betaLiteral base).base =
    BlsFp6Mul.fromFp G1.beta

private theorem capture_outside {base : Word} {s : State}
    (res : InitialResources base s) (capture : Captured s (wrapperCaptured s))
    (a : Word) (outside : ¬ (fullStack s).Contains a) :
    (wrapperCaptured s).mem.cells a = s.mem.cells a := by
  have valid : (savedStack s).Valid := by
    rw [saved_slice]
    exact slice_valid _ _ _ res.stackValid (by change 2384 ≤ 2384; decide) (by decide)
  have noSave : ¬ (savedStack s).Contains a := by
    intro hit
    rw [saved_slice] at hit
    exact outside (slice_inside _ _ _ res.stackValid (by change 2384 ≤ 2384; decide) (by decide) a hit)
  rw [capture.memory]
  exact writeWords_outside _ _ _ 12 a (caller_outside_delta _ valid a noSave)

theorem capture_scalar_pair {base : Word} {s t : State}
    (a : InitialResources base s) (b : InitialResources base t) (sp : s.sp = t.sp) :
    ∃ events, LinkedExecution (wrapperImageAt base) s events (wrapperCaptured s) ∧
      LinkedExecution (wrapperImageAt base) t events (wrapperCaptured t) ∧ events.length = 10 ∧
      Captured s (wrapperCaptured s) ∧ Captured t (wrapperCaptured t) ∧
      ProtectedReturn base s (wrapperCaptured s) ∧ ProtectedReturn base t (wrapperCaptured t) := by
  have facts {u : State} (res : InitialResources base u) :
      ((u.sp-96#64) &&& 15#64 = 0#64) ∧
      (∀ i : Fin 12, u.mem.canWrite (u.sp-96#64+BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true) := by
    refine ⟨BlsG1Double.ARM64.aligned_sub _ _ (beq_iff_eq.mp res.aligned) (by decide), ?_⟩
    have savedValid : (savedStack u).Valid := by
      rw [saved_slice]
      exact slice_valid _ _ _ res.stackValid (by change 2384 ≤ 2384; decide) (by decide)
    intro i
    have readInside (p : Word) (h : (savedStack u).Contains p) : (fullStack u).Contains p := by
      rw [saved_slice] at h
      exact slice_inside _ _ _ res.stackValid (by change 2384 ≤ 2384; decide) (by decide) p h
    exact caller_region_write _ _ savedValid (fun p h => res.stackWrite p (readInside p h))
      _ _ (by have := i.isLt; change _ ≤ 96; omega)
  obtain ⟨alignmentA, writeA⟩ := facts a
  obtain ⟨alignmentB, writeB⟩ := facts b
  have capS := wrapper_capture_effect s a.aligned alignmentA writeA
  have capT := wrapper_capture_effect t b.aligned alignmentB writeB
  have runS := wrapper_capture a.pc a.loaded a.live capS
  have runT := wrapper_capture b.pc b.loaded b.live capT
  have trace : decodedEvents wrapperCapture s = decodedEvents wrapperCapture t := by
    rw [wrapper_capture_observations s a.aligned alignmentA writeA,
      wrapper_capture_observations t b.aligned alignmentB writeB, a.pc, b.pc, sp]
  have resource {u : State} {events} (res : InitialResources base u) (cap : Captured u (wrapperCaptured u))
      (path : LinkedExecution (wrapperImageAt base) u events (wrapperCaptured u)) :
      ProtectedReturn base u (wrapperCaptured u) :=
    ⟨res.stackValid, res.resultValid, res.resultStack, res.stackRead, cap.stack, cap.output,
      res.scalar.stackAligned, path.keeps_code res.loaded, fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) cap.memory,
      capture_outside res cap⟩
  exact ⟨_, runS, trace ▸ runT, by rw [Crypto.HMACSHA256.ARM64.decodedEvents_length]; decide +kernel,
    capS, capT, resource a capS runS, resource b capT runT⟩

theorem input_read_only {base : Word} {initial s : State}
    (memory : FieldMemory base initial s) (source : s.readReg64 .x19 = initial.readReg64 .x0)
    (frame : ∀ a, ¬ (fullStack initial).Contains a → s.mem.cells a = initial.mem.cells a) :
    readPoint s.mem (s.readReg64 .x19) = readPoint initial.mem (initial.readReg64 .x0) := by
  rw [source]
  let p := initial.readReg64 .x0
  have words (i : Fin 3) :
      readWords s.mem (p + BitVec.ofNat 64 (48 * i.val)) =
      readWords initial.mem (p + BitVec.ofNat 64 (48 * i.val)) := by
    have fit : 48 * i.val + 48 ≤ 144 := by have := i.isLt; omega
    apply read_field_agree _ (slice_valid _ _ _ memory.inputValid fit (by decide))
    intro a inside
    have inPoint := slice_inside _ _ _ memory.inputValid fit (by decide) a inside
    exact frame a (fun stack => memory.inputAway a ⟨stack, inPoint⟩)
  have h0 : readWords s.mem p = readWords initial.mem p := by simpa using words 0
  have h1 : readWords s.mem (p + 48#64) = readWords initial.mem (p + 48#64) := words 1
  have h2 : readWords s.mem (p + 96#64) = readWords initial.mem (p + 96#64) := words 2
  change readPoint s.mem p = readPoint initial.mem p
  unfold readPoint
  rw [h0, h1, h2]

theorem operand_point_values {s : State} {ptr : Word}
    (canonical : BlsG1Neg.Valid (readPoint s.mem ptr)) :
    pointValue s.mem ptr = BlsG1Double.coordinates (decode (readPoint s.mem ptr)) := by
  rw [point_value, decode_coordinates _ canonical]

theorem input_probe_read {base : Word} {initial s : State} (memory : FieldMemory base initial s)
    (source : s.readReg64 .x19 = initial.readReg64 .x0) :
    Reads s.mem (Probe.input.address s) := by
  let region := slice (originalPoint initial) 96 48
  have fit : 96 + 48 ≤ (originalPoint initial).bytes := by change 144 ≤ 144; decide
  have valid := slice_valid _ _ _ memory.inputValid fit (by decide : 0 < 48)
  have r (p : Word) (h : region.Contains p) := memory.inputRead p
    (slice_inside _ _ _ memory.inputValid fit (by decide) p h)
  have addr : Probe.input.address s = region.base := by
    change s.readReg64 .x19 + 96#64 = _
    rw [source]
    rfl
  rw [addr]
  intro i
  exact caller_region_read _ _ valid r _ _ (by have := i.isLt; change _ ≤ 48; omega)

end Crypto.BlsG1InSubgroup.ARM64
