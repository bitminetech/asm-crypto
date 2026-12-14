import Proofs.BlsFp2Sqrt.RISCVPowerStage
import Proofs.BlsFp2Sqrt.RISCVCapturePair

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpSqrt (fromFp_canonical)
open Crypto.BlsFp6Mul (fromFp toFp)
open EthLib.Cryptography.Bls (Fp)

def normInput (s : CPU) : Fp := inputFp s 0 * inputFp s 0 + inputFp s 1 * inputFp s 1

def normRoot (s : CPU) : Fp := BlsFp2Sqrt.power (normInput s)

structure BodyMemory {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  input : ∀ p, (inputArea c.cpu).Contains p → s.mem.cells p = c.cpu.mem.cells p
  frame : ∀ p, ¬(childFrame c.cpu).Contains p → (∀ j : Fin 4, ¬(slot c.cpu j).Contains p) →
    s.mem.cells p = (runDecoded capture c.cpu).mem.cells p

theorem power_inside_child {base : Addr} (c : Invocation base) (p : Addr) :
    (powerFrame c.cpu).Contains p → (childFrame c.cpu).Contains p := by
  have shape : powerFrame c.cpu = Crypto.HMACSHA256.regionSlice (childFrame c.cpu) 112 1008 := by
    change (⟨(frame c.cpu).base+112#64, 1008⟩ : Crypto.Baseline.Region) =
      ⟨(frame c.cpu).base+0#64+112#64, 1008⟩
    rw [BitVec.add_zero]
  have valid := Crypto.HMACSHA256.regionSlice_valid (frame c.cpu) 0 1120 (frame_valid c)
    (by change 0+1120 ≤ 1424; decide)
  rw [shape]
  exact Crypto.HMACSHA256.regionSlice_inside _ _ _ valid (by change 112+1008 ≤ 1120; decide) p

theorem BodyMemory.captured {base : Addr} (c : Invocation base) : BodyMemory c (runDecoded capture c.cpu) :=
  ⟨fun p held => captured_outside c p (fun h => c.stackInput p ⟨h, held⟩), fun _ _ _ => rfl⟩

theorem input_at {base : Addr} {c : Invocation base} {s : CPU} (stable : BodyMemory c s) (j : Fin 2) :
    (readLimbs s.mem (coefficient c.cpu j).base).value = fromFp (inputFp c.cpu j) :=
  coefficient_kept (fun p h => h.elim
    (fun a => stable.input p (coefficient_inside c 0 a)) (fun b => stable.input p (coefficient_inside c 1 b))) j

private theorem carry_input {base : Addr} {c : Invocation base} {i : Site}
    {before out : CPU} {v : Nat} (a : AtCall c i before)
    (r : ScalarResult c i (entered i before) out v) (steady : BodyMemory c before) : BodyMemory c out := by
  have regs := enter_effect c i before a.pc a.pointers
  refine ⟨?_, ?_⟩
  · intro p input
    exact (r.frame p (fun hit => c.stackInput p ⟨child_inside c p hit, input⟩)
      (fun hit => c.stackInput p ⟨slot_inside c _ hit, input⟩)).trans
      ((congrArg (fun m : Arm64.Memory => m.cells p) regs.memory).trans (steady.input p input))
  · intro p child slots
    exact (r.frame p child (slots _)).trans
      ((congrArg (fun m : Arm64.Memory => m.cells p) regs.memory).trans (steady.frame p child slots))

private theorem next_scalar {base : Addr} {c : Invocation base} {i j : Site} {s out : CPU} {v : Nat}
    (result : ScalarResult c i (entered i s) out v) (context : Context c out)
    (next : (site i).offset + 4 = (site j).start) : AtCall c j out := by
  refine ⟨?_, result.pointers, context⟩
  rw [result.pc, resume, next]

theorem reduced {n : Nat} {a : Fp} (value : n = fromFp a) : n < modulus :=
  value.symm ▸ fromFp_canonical a

structure NormCalls {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  pc : s.pc = base + 94#64
  context : Context c s
  pointers : Pointers c s
  stillInput : BodyMemory c s
  root : workspace c.cpu s 0 = fromFp (normRoot c.cpu)
  norm : workspace c.cpu s 1 = fromFp (normInput c.cpu)
  squared : workspace c.cpu s 2 = fromFp (normRoot c.cpu * normRoot c.cpu)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
theorem norm_calls {base : Addr} {c d : Invocation base} (same : SamePublic c d) {s t : CPU}
    (left : AtCall c 0 s) (right : AtCall d 0 t) (inputS : BodyMemory c s) (inputT : BodyMemory d t) :
    ∃ x y events, events.length ≤ 511000 ∧ Native c s events x ∧ Native d t events y ∧ NormCalls c x ∧ NormCalls d y := by
  have realS : scalarRight c 0 s = fromFp (inputFp c.cpu 0) := input_at inputS 0
  have realT : scalarRight d 0 t = fromFp (inputFp d.cpu 0) := input_at inputT 0
  obtain ⟨s1, t1, e1, n1, ps1, pt1, cs1, ct1, rs1, rt1⟩ :=
    paired_multiply same rfl left right (reduced realS) (reduced realT)
  have square_real {k : Invocation base} {v o : CPU} (input : BodyMemory k v)
      (result : ScalarResult k 0 (entered 0 v) o (BlsFpMul.referenceValue (scalarLeft k 0 v) (scalarRight k 0 v))) :
      workspace k.cpu o 2 = fromFp (inputFp k.cpu 0 * inputFp k.cpu 0) := by
    have eq : workspace k.cpu o 2 = BlsFpMul.referenceValue
        (readLimbs v.mem (coefficient k.cpu 0).base).value (readLimbs v.mem (coefficient k.cpu 0).base).value :=
      result.numerical
    rw [eq, input_at input 0, mul_value]
  have squareS := square_real inputS rs1
  have squareT := square_real inputT rt1
  have i1S := carry_input left rs1 inputS
  have i1T := carry_input right rt1 inputT
  have a1 : AtCall c 1 s1 := next_scalar rs1 cs1 rfl
  have b1 : AtCall d 1 t1 := next_scalar rt1 ct1 rfl
  have imagS : scalarRight c 1 s1 = fromFp (inputFp c.cpu 1) := input_at i1S 1
  have imagT : scalarRight d 1 t1 = fromFp (inputFp d.cpu 1) := input_at i1T 1
  obtain ⟨s2, t2, e2, n2, ps2, pt2, cs2, ct2, rs2, rt2⟩ :=
    paired_multiply same rfl a1 b1 (reduced imagS) (reduced imagT)
  have square_imag {k : Invocation base} {v o : CPU} (input : BodyMemory k v)
      (result : ScalarResult k 1 (entered 1 v) o (BlsFpMul.referenceValue (scalarLeft k 1 v) (scalarRight k 1 v))) :
      workspace k.cpu o 0 = fromFp (inputFp k.cpu 1 * inputFp k.cpu 1) := by
    have eq : workspace k.cpu o 0 = BlsFpMul.referenceValue
        (readLimbs v.mem (coefficient k.cpu 1).base).value (readLimbs v.mem (coefficient k.cpu 1).base).value :=
      result.numerical
    rw [eq, input_at input 1, mul_value]
  have sqImagS := square_imag i1S rs2
  have sqImagT := square_imag i1T rt2
  have sqRealS := (scalar_saved (enter_effect c 1 s1 a1.pc a1.pointers) rs2 2 (by decide)).trans squareS
  have sqRealT := (scalar_saved (enter_effect d 1 t1 b1.pc b1.pointers) rt2 2 (by decide)).trans squareT
  have i2S := carry_input a1 rs2 i1S
  have i2T := carry_input b1 rt2 i1T
  have a2 : AtCall c 2 s2 := next_scalar rs2 cs2 rfl
  have b2 : AtCall d 2 t2 := next_scalar rt2 ct2 rfl
  obtain ⟨s3, t3, e3, n3, ps3, pt3, cs3, ct3, rs3, rt3⟩ :=
    paired_addition same rfl a2 b2 (reduced sqRealS) (reduced sqImagS) (reduced sqRealT) (reduced sqImagT)
  have added {k : Invocation base} {v o : CPU}
      (r : workspace k.cpu v 2 = fromFp (inputFp k.cpu 0 * inputFp k.cpu 0))
      (i : workspace k.cpu v 0 = fromFp (inputFp k.cpu 1 * inputFp k.cpu 1))
      (result : ScalarResult k 2 (entered 2 v) o ((scalarLeft k 2 v + scalarRight k 2 v) % modulus)) :
      workspace k.cpu o 1 = fromFp (normInput k.cpu) := by
    have eq : workspace k.cpu o 1 = (workspace k.cpu v 2 + workspace k.cpu v 0) % modulus := result.numerical
    rw [eq, r, i, add_value]
    rfl
  have normS := added sqRealS sqImagS rs3
  have normT := added sqRealT sqImagT rt3
  have i3S := carry_input a2 rs3 i2S
  have i3T := carry_input b2 rt3 i2T
  have a3 : AtCall c 3 s3 := next_scalar rs3 cs3 rfl
  have b3 : AtCall d 3 t3 := next_scalar rt3 ct3 rfl
  obtain ⟨s4, t4, e4, n4, ps4, pt4, pcS, pcT, rs4, rt4⟩ :=
    power_stage same ⟨.inl ⟨rfl, rfl⟩⟩ a3 b3 (reduced normS) (reduced normT)
  have power_finish {k : Invocation base} {v o : CPU} (a : AtCall k 3 v)
      (result : SqrtPowerResult k 0 (entered 3 v) o)
      (value : workspace k.cpu v 1 = fromFp (normInput k.cpu)) :
      workspace k.cpu o 0 = fromFp (normRoot k.cpu) := by
    have regs := enter_effect k 3 v a.pc a.pointers
    have written : workspace k.cpu o 0 = fromFp (BlsFp2Sqrt.power (toFp (workspace k.cpu (entered 3 v) 1))) :=
      result.output
    rw [written, workspace, regs.memory]
    change fromFp (BlsFp2Sqrt.power (toFp (workspace k.cpu v 1))) = _
    rw [value, roundtrip]
    rfl
  have rootS := power_finish a3 rs4 normS
  have rootT := power_finish b3 rt4 normT
  have a4 : AtCall c 4 s4 := ⟨pcS, rs4.pointers, rs4.context⟩
  have b4 : AtCall d 4 t4 := ⟨pcT, rt4.pointers, rt4.context⟩
  obtain ⟨s5, t5, e5, n5, ps5, pt5, cs5, ct5, rs5, rt5⟩ :=
    paired_multiply same rfl a4 b4 (reduced rootS) (reduced rootT)
  have after_power {k : Invocation base} {v o : CPU} (a : AtCall k 3 v)
      (result : SqrtPowerResult k 0 (entered 3 v) o)
      (j : Fin 4) (different : (0 : Fin 4) ≠ j) (canon : workspace k.cpu v 1 < modulus) :
      workspace k.cpu o j = workspace k.cpu v j := by
    have regs := enter_effect k 3 v a.pc a.pointers
    have args := norm_power_at regs (by simpa only [workspace, regs.memory] using canon)
    apply keep_workspace
    intro p held
    exact (result.result.frame p (fun hit => pow_stack_separate k j p ⟨power_frame args ▸ hit, held⟩)
      (fun hit => distinct_slots k different p ⟨args.result ▸ hit, held⟩)).trans
      (congrArg (fun m : Arm64.Memory => m.cells p) regs.memory)
  have square_root {k : Invocation base} {v o : CPU}
      (r : workspace k.cpu v 0 = fromFp (normRoot k.cpu))
      (result : ScalarResult k 4 (entered 4 v) o (BlsFpMul.referenceValue (scalarLeft k 4 v) (scalarRight k 4 v))) :
      workspace k.cpu o 2 = fromFp (normRoot k.cpu * normRoot k.cpu) := by
    have eq : workspace k.cpu o 2 = BlsFpMul.referenceValue (workspace k.cpu v 0) (workspace k.cpu v 0) := result.numerical
    rw [eq, r, mul_value]
  have keep_power_input {k : Invocation base} {v o : CPU} (a : AtCall k 3 v)
      (result : SqrtPowerResult k 0 (entered 3 v) o) (steady : BodyMemory k v)
      (canon : workspace k.cpu v 1 < modulus) : BodyMemory k o := by
    have regs := enter_effect k 3 v a.pc a.pointers
    have args := norm_power_at regs (by simpa only [workspace, regs.memory] using canon)
    refine ⟨?_, ?_⟩
    · intro p input
      exact (result.result.frame p (fun h => k.stackInput p ⟨pow_frame_inside k p (power_frame args ▸ h), input⟩)
        (fun h => k.stackInput p ⟨slot_inside k 0 (args.result ▸ h), input⟩)).trans
        ((congrArg (fun m : Arm64.Memory => m.cells p) regs.memory).trans (steady.input p input))
    · intro p child slots
      have inside : (powerFrame k.cpu).Contains p → (childFrame k.cpu).Contains p := power_inside_child k p
      exact (result.result.frame p (fun h => child (inside (power_frame args ▸ h)))
        (fun h => slots 0 (args.result ▸ h))).trans
        ((congrArg (fun m : Arm64.Memory => m.cells p) regs.memory).trans (steady.frame p child slots))

  have joined := Native.append (Native.append (Native.append (Native.append ps1 ps2) ps3) ps4) ps5
  have joinedT := Native.append (Native.append (Native.append (Native.append pt1 pt2) pt3) pt4) pt5
  have fS := enter_effect c 4 s4 a4.pc a4.pointers
  have fT := enter_effect d 4 t4 b4.pc b4.pointers
  have afterS := carry_input a4 rs5 (keep_power_input a3 rs4 i3S (reduced normS))
  have afterT := carry_input b4 rt5 (keep_power_input b3 rt4 i3T (reduced normT))
  have keptS := (scalar_saved fS rs5 0 (by decide)).trans rootS
  have keptT := (scalar_saved fT rt5 0 (by decide)).trans rootT
  have preservedS := (scalar_saved fS rs5 1 (by decide)).trans ((after_power a3 rs4 1 (by decide) (reduced normS)).trans normS)
  have preservedT := (scalar_saved fT rt5 1 (by decide)).trans ((after_power b3 rt4 1 (by decide) (reduced normT)).trans normT)
  refine ⟨s5, t5, _, ?_, joined, joinedT,
    ⟨rs5.pc, cs5, rs5.pointers, afterS, keptS, preservedS, square_root rootS rs5⟩,
    ⟨rt5.pc, ct5, rt5.pointers, afterT, keptT, preservedT, square_root rootT rt5⟩⟩
  simp only [List.length_append]
  have bound1 : (invokeCode 0).length + BlsFp2Inverse.RISCV64.mulCode.length ≤ 3000 := by decide +kernel
  have bound2 : (invokeCode 1).length + BlsFp2Inverse.RISCV64.mulCode.length ≤ 3000 := by decide +kernel
  have bound3 : (invokeCode 2).length + BlsFpAdd.RISCV64.Standard.fullCode.length ≤ 1000 := by decide +kernel
  have bound4 : (invokeCode 3).length + BlsFpPow.RISCV64.Standard.instructionBound ≤ 501000 := by decide +kernel
  have bound5 : (invokeCode 4).length + BlsFp2Inverse.RISCV64.mulCode.length ≤ 3000 := by decide +kernel
  omega

end Crypto.BlsFp2Sqrt.RISCV64
