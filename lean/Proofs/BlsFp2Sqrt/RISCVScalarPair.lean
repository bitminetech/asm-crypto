import Proofs.BlsFp2Sqrt.RISCVMachineCall
import Proofs.BlsFp2Sqrt.RISCVScalarStage

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.BlsFp2Inverse.RISCV64 (mulCode multiply_kept)

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR.RISCV64 (observations observations_length runDecoded)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus)

structure AtCall {base : Addr} (c : Invocation base) (i : Site) (s : CPU) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (site i).start
  pointers : Pointers c s
  context : Context c s

def scalarLeft {base : Addr} (c : Invocation base) (i : Site) (s : CPU) :=
  (readLimbs s.mem (operandArea base c.cpu (site i).firstArg).base).value

def scalarRight {base : Addr} (c : Invocation base) (i : Site) (s : CPU) :=
  (readLimbs s.mem (rightArea base c.cpu i).base).value

private theorem call_inputs {base : Addr} {c : Invocation base} {i : Site} {s entry : CPU}
    (r : Entered c i s entry) (kind : scalarSites i) :
    (readLimbs entry.mem (entry.reg 10#5)).value = scalarLeft c i s ∧
    (readLimbs entry.mem (entry.reg 11#5)).value = scalarRight c i s := by
  have operands := scalar_at r kind
  exact ⟨by rw [show entry.reg 10#5 = _ from operands.lhs, r.memory]; rfl,
    by rw [show entry.reg 11#5 = _ from operands.rhs, r.memory]; rfl⟩

theorem paired_multiply {base : Addr} {c d : Invocation base} (same : SamePublic c d)
    {i : Site} (kind : (site i).routine = .multiply) {s t : CPU} (a : AtCall c i s) (b : AtCall d i t)
    (rightS : scalarRight c i s < modulus) (rightT : scalarRight d i t < modulus) :
    ∃ x y events, events.length = (invokeCode i).length + mulCode.length ∧
      Native c s events x ∧ Native d t events y ∧ Context c x ∧ Context d y ∧
      ScalarResult c i (entered i s) x (BlsFpMul.referenceValue (scalarLeft c i s) (scalarRight c i s)) ∧
      ScalarResult d i (entered i t) y (BlsFpMul.referenceValue (scalarLeft d i t) (scalarRight d i t)) := by
  obtain ⟨headS, ctxS, regsS⟩ := invoke_run i a.pc a.pointers a.context
  obtain ⟨headT, ctxT, regsT⟩ := invoke_run i b.pc b.pointers b.context
  have hS := call_inputs regsS (.inl kind)
  have hT := call_inputs regsT (.inl kind)
  obtain ⟨pathS, nextS, valueS⟩ := multiply_stage kind regsS ctxS (hS.2.symm ▸ rightS)
  obtain ⟨pathT, nextT, valueT⟩ := multiply_stage kind regsT ctxT (hT.2.symm ▸ rightT)
  have head : invokeObservations i s = invokeObservations i t := prepare_public i a.pc b.pc
  have tail := multiplication_public (scalar_public same (.inl kind) regsS regsT)
  rw [← head] at headT
  rw [← tail] at pathT
  rw [hS.1, hS.2] at valueS
  rw [hT.1, hT.2] at valueT
  exact ⟨_, _, _, by rw [List.length_append, invokeObservations, observations_length, observations_length],
    .append headS pathS, .append headT pathT, nextS, nextT, valueS, valueT⟩

theorem paired_addition {base : Addr} {c d : Invocation base} (same : SamePublic c d)
    {i : Site} (kind : (site i).routine = .addition) {s t : CPU} (a : AtCall c i s) (b : AtCall d i t)
    (ls : scalarLeft c i s < modulus) (rs : scalarRight c i s < modulus)
    (lt : scalarLeft d i t < modulus) (rt : scalarRight d i t < modulus) :
    ∃ x y events, events.length = (invokeCode i).length + BlsFpAdd.RISCV64.Standard.fullCode.length ∧
      Native c s events x ∧ Native d t events y ∧ Context c x ∧ Context d y ∧
      ScalarResult c i (entered i s) x ((scalarLeft c i s + scalarRight c i s) % modulus) ∧
      ScalarResult d i (entered i t) y ((scalarLeft d i t + scalarRight d i t) % modulus) := by
  obtain ⟨headS, ctxS, regsS⟩ := invoke_run i a.pc a.pointers a.context
  obtain ⟨headT, ctxT, regsT⟩ := invoke_run i b.pc b.pointers b.context
  have hS := call_inputs regsS (.inr kind)
  have hT := call_inputs regsT (.inr kind)
  obtain ⟨pathS, nextS, valueS⟩ := addition_stage kind regsS ctxS (hS.1.symm ▸ ls) (hS.2.symm ▸ rs)
  obtain ⟨pathT, nextT, valueT⟩ := addition_stage kind regsT ctxT (hT.1.symm ▸ lt) (hT.2.symm ▸ rt)
  have head : invokeObservations i s = invokeObservations i t := prepare_public i a.pc b.pc
  have tail := BlsFpAdd.RISCV64.Standard.entry_public (scalar_public same (.inr kind) regsS regsT)
  rw [← head] at headT
  rw [← tail] at pathT
  rw [hS.1, hS.2] at valueS
  rw [hT.1, hT.2] at valueT
  exact ⟨_, _, _, by rw [List.length_append, invokeObservations, observations_length, observations_length],
    .append headS pathS, .append headT pathT, nextS, nextT, valueS, valueT⟩

end Crypto.BlsFp2Sqrt.RISCV64
