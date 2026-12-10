import Proofs.Ed25519ScalarReduce.RISCVWholeScheduled

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 14000
set_option maxHeartbeats 6300000

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.AES128CTR.RISCV64 (Op run_core observations_append)
open Crypto.Poly1305.RISCV64 (execute PublicFlow publicPath public_path scalar callerLeave)

structure SamePublic (s t : CPU) : Prop where
  stack : s.reg 2#5 = t.reg 2#5
  input : s.reg 10#5 = t.reg 10#5
  output : s.reg 11#5 = t.reg 11#5
  returnAddress : s.reg 1#5 = t.reg 1#5

private theorem core_observations (code : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    Crypto.AES128CTR.RISCV64.observations (code.map Op.core) s =
      Crypto.Poly1305.RISCV64.observations code s := by
  induction code generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.map_cons, Crypto.AES128CTR.RISCV64.observations, Crypto.Poly1305.RISCV64.observations,
      Op.accesses, Op.step, ih]

private def Fragment.publicInputs : Fragment → List Reg
  | .first => [0, 2, 10]
  | _ => [0, 2]

private def Fragment.publicPrefix (fragment : Fragment) : List Crypto.Poly1305.RISCV64.Op :=
  match fragment with
  | .restore => release.dropLast
  | _ => fragment.code

private theorem Fragment.publicCheck (fragment : Fragment) :
    (publicPath fragment.publicPrefix fragment.publicInputs).isSome = true := by
  cases fragment <;> decide +kernel

private theorem release_tail : release.dropLast ++ [scalar .ret 2] = release := by decide +kernel

theorem Fragment.trace_public (fragment : Fragment) {s t : CPU} (same : PublicFlow fragment.publicInputs s t) :
    wrapperTrace fragment s = wrapperTrace fragment t := by
  obtain ⟨known, checked⟩ := Option.isSome_iff_exists.mp fragment.publicCheck
  have pair := public_path checked same
  unfold wrapperTrace
  cases fragment
  case restore =>
    simp only [Fragment.code]
    rw [← release_tail]
    simp only [List.map_append, observations_append, run_core, core_observations]
    have preludeTrace : Crypto.Poly1305.RISCV64.observations release.dropLast s =
        Crypto.Poly1305.RISCV64.observations release.dropLast t := pair.1
    rw [preludeTrace]
    have cursor : (execute release.dropLast s).pc = (execute release.dropLast t).pc := pair.2.pc
    simp [Crypto.Poly1305.RISCV64.observations, Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
      scalar, cursor]
  all_goals
    rw [core_observations, core_observations]
    exact pair.1

private theorem public_small {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    PublicFlow [0, 2] s t := by
  refine ⟨pc, ?_⟩
  intro r hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl
  · rw [Crypto.RISCV64.reg_zero, Crypto.RISCV64.reg_zero]
  · exact sp

private theorem mul_trace_public {s t : CPU} (same : Crypto.P256.ModAdd.RISCV64.SameAddresses s t) :
    mulTrace s = mulTrace t := by
  unfold mulTrace
  rw [core_observations, core_observations]
  apply ScalarMul.RISCV64.public_trace
  refine ⟨same.pc, ?_⟩
  intro r hit
  change r ∈ ([1, 2, 10, 11, 12, 13] : List Reg) at hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl
  · exact same.link
  · exact same.stack
  · exact same.result
  · exact same.left
  · exact same.right
  · exact same.modulus

private theorem local_public {s t : CPU} (same : SamePublic s t) :
    (localRegion s).base = (localRegion t).base := by
  have sp : s.reg 2 = t.reg 2 := same.stack
  rw [local_base, local_base, sp]

attribute [local irreducible] lowerEntry upperEntry sumEntry finalEntry afterLower afterUpper afterSum afterFinal
  wrapperTrace mulTrace addTrace

theorem whole_trace_public {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    trace a.cpu = trace b.cpu := by
  have localSame := local_public same
  obtain ⟨_, aLow⟩ := a.lower_run
  obtain ⟨_, bLow⟩ := b.lower_run
  obtain ⟨_, aHigh⟩ := a.upper_run
  obtain ⟨_, bHigh⟩ := b.upper_run
  obtain ⟨_, aFinal⟩ := a.final_run
  obtain ⟨_, bFinal⟩ := b.final_run
  have loA := a.lower_inputs
  have loB := b.lower_inputs
  have hiA := a.upper_inputs
  have hiB := b.upper_inputs
  have sumA := a.sum_inputs
  have sumB := b.sum_inputs
  have lastA := a.final_inputs
  have lastB := b.final_inputs
  have first : wrapperTrace .first a.cpu = wrapperTrace .first b.cpu := by
    apply Fragment.trace_public
    refine ⟨a.entry.trans b.entry.symm, ?_⟩
    intro r has
    change r ∈ ([0, 2, 10] : List Reg) at has
    simp only [List.mem_cons, List.not_mem_nil, or_false] at has
    rcases has with rfl | rfl | rfl
    · rw [Crypto.RISCV64.reg_zero, Crypto.RISCV64.reg_zero]
    · exact same.stack
    · exact same.input
  have low := mul_trace_public (s := lowerEntry a.cpu) (t := lowerEntry b.cpu)
    ⟨loA.pc.trans loB.pc.symm, loA.right.trans loB.right.symm, loA.table.trans loB.table.symm,
      loA.result.trans ((congrArg (· + 64#64) localSame).trans loB.result.symm),
      loA.left.trans (localSame.trans loB.left.symm), loA.returnLink.trans loB.returnLink.symm,
      loA.stack.trans (localSame.trans loB.stack.symm)⟩
  have toHigh := Fragment.trace_public .second (public_small (aLow.cursor.trans bLow.cursor.symm)
    (aLow.stack.trans (localSame.trans bLow.stack.symm)))
  have high := mul_trace_public (s := upperEntry a.cpu) (t := upperEntry b.cpu)
    ⟨hiA.pc.trans hiB.pc.symm, hiA.right.trans hiB.right.symm, hiA.table.trans hiB.table.symm,
      hiA.result.trans ((congrArg (· + 96#64) localSame).trans hiB.result.symm),
      hiA.left.trans ((congrArg (· + 32#64) localSame).trans hiB.left.symm), hiA.returnLink.trans hiB.returnLink.symm,
      hiA.stack.trans (localSame.trans hiB.stack.symm)⟩
  have toSum := Fragment.trace_public .add (public_small (aHigh.cursor.trans bHigh.cursor.symm)
    (aHigh.stack.trans (localSame.trans bHigh.stack.symm)))
  have sum : addTrace (sumEntry a.cpu) = addTrace (sumEntry b.cpu) := by
    unfold addTrace
    exact Crypto.Ed25519.ScalarAdd.RISCV64.public_trace
      ⟨sumA.pc.trans sumB.pc.symm, sumA.left.trans ((congrArg (· + 64#64) localSame).trans sumB.left.symm),
        sumA.right.trans ((congrArg (· + 96#64) localSame).trans sumB.right.symm), sumA.table.trans sumB.table.symm,
        sumA.result.trans (localSame.trans sumB.result.symm), sumA.returnLink.trans sumB.returnLink.symm,
        sumA.stack.trans (localSame.trans sumB.stack.symm)⟩
  have toFinal := Fragment.trace_public .final (public_small (a.sum_run.cursor.trans b.sum_run.cursor.symm)
    (a.sum_run.stack.trans (localSame.trans b.sum_run.stack.symm)))
  have last := mul_trace_public (s := finalEntry a.cpu) (t := finalEntry b.cpu)
    ⟨lastA.pc.trans lastB.pc.symm, lastA.right.trans ((congrArg (· + 32#64) localSame).trans lastB.right.symm),
      lastA.table.trans lastB.table.symm, lastA.result.trans (same.output.trans lastB.result.symm),
      lastA.left.trans (localSame.trans lastB.left.symm), lastA.returnLink.trans lastB.returnLink.symm,
      lastA.stack.trans (localSame.trans lastB.stack.symm)⟩
  have leave := Fragment.trace_public .restore (public_small (aFinal.cursor.trans bFinal.cursor.symm)
    (aFinal.stack.trans (localSame.trans bFinal.stack.symm)))
  rw [trace, trace, first, low, toHigh, high, toSum, sum, toFinal, last, leave]

end Crypto.Ed25519.ScalarReduce.RISCV64
