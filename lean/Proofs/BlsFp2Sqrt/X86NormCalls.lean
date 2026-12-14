import Proofs.BlsFp2Sqrt.X86Flow

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpSqrt (fromFp_canonical)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography.Bls (Fp)

def normInput (s : Cpu) : Fp := inputFp s 0 * inputFp s 0 + inputFp s 1 * inputFp s 1

def normRoot (s : Cpu) : Fp := BlsFp2Sqrt.power (normInput s)

theorem reduced {n : Nat} {a : Fp} (value : n = fromFp a) : n < modulus :=
  value.symm ▸ fromFp_canonical a

structure NormCalls {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = base + 119#64
  live : s.ms = none
  context : Context c s
  pointers : Pointers c s
  stillInput : BodyMemory c s
  root : workspace c.cpu s 0 = fromFp (normRoot c.cpu)
  norm : workspace c.cpu s 1 = fromFp (normInput c.cpu)
  squared : workspace c.cpu s 2 = fromFp (normRoot c.cpu * normRoot c.cpu)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
theorem norm_calls {base : Val} {c d : Invocation base} (same : SamePublic c d) {s t : Cpu}
    (left : AtCall c 0 s) (right : AtCall d 0 t) (inputS : BodyMemory c s) (inputT : BodyMemory d t) :
    ∃ x y events, events.length ≤ 509000 ∧ LinkedReplay (family base) c.authority s events x ∧
      LinkedReplay (family base) d.authority t events y ∧ NormCalls c x ∧ NormCalls d y := by
  have realS : scalarRight c 0 s = fromFp (inputFp c.cpu 0) := input_at inputS 0
  have realT : scalarRight d 0 t = fromFp (inputFp d.cpu 0) := input_at inputT 0
  obtain ⟨s1, t1, e1, count1, ps1, pt1, rs1, rt1⟩ :=
    multiply_wrapper same rfl left right (reduced realS) (reduced realT)
  have square_real {k : Invocation base} {v o : Cpu} (input : BodyMemory k v)
      (result : ScalarUpdated k 0 v o (BlsFpMul.referenceValue (scalarLeft k 0 v) (scalarRight k 0 v))) :
      workspace k.cpu o 2 = fromFp (inputFp k.cpu 0 * inputFp k.cpu 0) := by
    have eq : workspace k.cpu o 2 = BlsFpMul.referenceValue
        (readLimbs v.mem (coefficient k.cpu 0).base).value (readLimbs v.mem (coefficient k.cpu 0).base).value :=
      result.result
    rw [eq, input_at input 0, mul_value]
  have squareS := square_real inputS rs1
  have squareT := square_real inputT rt1
  have i1S := rs1.input inputS
  have i1T := rt1.input inputT
  have a1 : AtCall c 1 s1 := rs1.next rfl
  have b1 : AtCall d 1 t1 := rt1.next rfl
  have imagS : scalarRight c 1 s1 = fromFp (inputFp c.cpu 1) := input_at i1S 1
  have imagT : scalarRight d 1 t1 = fromFp (inputFp d.cpu 1) := input_at i1T 1
  obtain ⟨s2, t2, e2, count2, ps2, pt2, rs2, rt2⟩ :=
    multiply_wrapper same rfl a1 b1 (reduced imagS) (reduced imagT)
  have square_imag {k : Invocation base} {v o : Cpu} (input : BodyMemory k v)
      (result : ScalarUpdated k 1 v o (BlsFpMul.referenceValue (scalarLeft k 1 v) (scalarRight k 1 v))) :
      workspace k.cpu o 0 = fromFp (inputFp k.cpu 1 * inputFp k.cpu 1) := by
    have eq : workspace k.cpu o 0 = BlsFpMul.referenceValue
        (readLimbs v.mem (coefficient k.cpu 1).base).value (readLimbs v.mem (coefficient k.cpu 1).base).value :=
      result.result
    rw [eq, input_at input 1, mul_value]
  have sqImagS := square_imag i1S rs2
  have sqImagT := square_imag i1T rt2
  have sqRealS := (rs2.slot 2 (by decide)).trans squareS
  have sqRealT := (rt2.slot 2 (by decide)).trans squareT
  have i2S := rs2.input i1S
  have i2T := rt2.input i1T
  have a2 : AtCall c 2 s2 := rs2.next rfl
  have b2 : AtCall d 2 t2 := rt2.next rfl
  obtain ⟨s3, t3, e3, count3, ps3, pt3, rs3, rt3⟩ :=
    addition_wrapper same rfl a2 b2 (reduced sqRealS) (reduced sqImagS) (reduced sqRealT) (reduced sqImagT)
  have added {k : Invocation base} {v o : Cpu}
      (r : workspace k.cpu v 2 = fromFp (inputFp k.cpu 0 * inputFp k.cpu 0))
      (i : workspace k.cpu v 0 = fromFp (inputFp k.cpu 1 * inputFp k.cpu 1))
      (result : ScalarUpdated k 2 v o ((scalarLeft k 2 v + scalarRight k 2 v) % modulus)) :
      workspace k.cpu o 1 = fromFp (normInput k.cpu) := by
    have eq : workspace k.cpu o 1 = (workspace k.cpu v 2 + workspace k.cpu v 0) % modulus := result.result
    rw [eq, r, i, add_value]
    rfl
  have normS := added sqRealS sqImagS rs3
  have normT := added sqRealT sqImagT rt3
  have i3S := rs3.input i2S
  have i3T := rt3.input i2T
  have a3 : AtCall c 3 s3 := rs3.next rfl
  have b3 : AtCall d 3 t3 := rt3.next rfl
  obtain ⟨s4, t4, e4, count4, ps4, pt4, rs4, rt4⟩ :=
    power_stage same (.inl ⟨rfl, rfl⟩) a3 b3 (reduced normS) (reduced normT)
  have rootS : workspace c.cpu s4 0 = fromFp (normRoot c.cpu) := by
    rw [rs4.value, normS, roundtrip]
    rfl
  have rootT : workspace d.cpu t4 0 = fromFp (normRoot d.cpu) := by
    rw [rt4.value, normT, roundtrip]
    rfl
  have a4 : AtCall c 4 s4 := ⟨rs4.pc, rs4.live, rs4.pointers, rs4.context⟩
  have b4 : AtCall d 4 t4 := ⟨rt4.pc, rt4.live, rt4.pointers, rt4.context⟩
  obtain ⟨s5, t5, e5, count5, ps5, pt5, rs5, rt5⟩ :=
    multiply_wrapper same rfl a4 b4 (reduced rootS) (reduced rootT)
  have square_root {k : Invocation base} {v o : Cpu}
      (r : workspace k.cpu v 0 = fromFp (normRoot k.cpu))
      (result : ScalarUpdated k 4 v o (BlsFpMul.referenceValue (scalarLeft k 4 v) (scalarRight k 4 v))) :
      workspace k.cpu o 2 = fromFp (normRoot k.cpu * normRoot k.cpu) := by
    have eq : workspace k.cpu o 2 = BlsFpMul.referenceValue (workspace k.cpu v 0) (workspace k.cpu v 0) := result.result
    rw [eq, r, mul_value]
  have leftPath := (((ps1.append ps2).append ps3).append ps4).append ps5
  have rightPath := (((pt1.append pt2).append pt3).append pt4).append pt5
  have small : ((((e1++e2)++e3)++e4)++e5).length ≤ 509000 := by
    simp only [List.length_append]
    omega
  exact ⟨s5, t5, _, small, leftPath, rightPath,
    ⟨rs5.pc, rs5.live, rs5.context, rs5.pointers, rs5.input (rs4.input i3S),
      (rs5.slot 0 (by decide)).trans rootS,
      (rs5.slot 1 (by decide)).trans ((rs4.slot 1 (by decide)).trans normS), square_root rootS rs5⟩,
    ⟨rt5.pc, rt5.live, rt5.context, rt5.pointers, rt5.input (rt4.input i3T),
      (rt5.slot 0 (by decide)).trans rootT,
      (rt5.slot 1 (by decide)).trans ((rt4.slot 1 (by decide)).trans normT), square_root rootT rt5⟩⟩

end Crypto.BlsFp2Sqrt.X86_64
