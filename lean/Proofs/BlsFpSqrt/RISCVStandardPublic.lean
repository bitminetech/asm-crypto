import Proofs.BlsFpSqrt.RISCVStandardPath
import Proofs.BlsFpMul.RISCVStandardTrace

namespace Crypto.BlsFpSqrt.RISCV64.Standard

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath public_path observations Replay execute)

structure SamePublic {base : Addr} (c d : Invocation base) : Prop where
  stack : c.cpu.reg 2#5 = d.cpu.reg 2#5
  input : (inputArea c.cpu).base = (inputArea d.cpu).base
  output : (outputArea c.cpu).base = (outputArea d.cpu).base
  link : c.cpu.reg 1#5 = d.cpu.reg 1#5
  status : accepted c.cpu = accepted d.cpu

private theorem zero_agrees (s t : CPU) : s.reg 0#5 = t.reg 0#5 :=
  (Crypto.RISCV64.reg_zero s).trans (Crypto.RISCV64.reg_zero t).symm

theorem observed_public {s t : CPU} {known : List Reg} {ops : List Crypto.Poly1305.RISCV64.Op}
    (flow : PublicFlow known s t) (paths : (publicPath ops known).isSome = true) :
    observations ops s = observations ops t := by
  obtain ⟨_, valid⟩ := Option.isSome_iff_exists.mp paths
  exact (public_path valid flow).1

theorem front_public {base : Addr} {c d : Invocation base} (known : SamePublic c d) :
    observations (entry ++ [call 0]) c.cpu = observations (entry ++ [call 0]) d.cpu := by
  have flow : PublicFlow [0#5, 2#5] c.cpu d.cpu := by
    refine ⟨c.pc.trans d.pc.symm, ?_⟩
    intro r inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl
    · exact zero_agrees _ _
    · exact known.stack
  apply observed_public flow
  decide +kernel

theorem powers_paired {base : Addr} {c d : Invocation base} (known : SamePublic c d) :
    ∃ s t events, events.length ≤ Crypto.BlsFpPow.RISCV64.Standard.instructionBound + 30 ∧
      AfterPower c s events ∧ AfterPower d t events := by
  obtain ⟨prefixS, setupS⟩ := power_prelude c
  obtain ⟨prefixT, setupT⟩ := power_prelude d
  have exactS := setupS.observations_eq
  have exactT := setupT.observations_eq
  have samePrefix := exactS.trans ((front_public known).trans exactT.symm)
  let callS := powerInvocation c setupS
  let callT := powerInvocation d setupT
  have same : Crypto.BlsFpPow.RISCV64.Standard.SamePublic callS callT := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (powerEntry base c.cpu).reg 2#5 = (powerEntry base d.cpu).reg 2#5
      rw [power_stack c, power_stack d, known.stack]
    · exact (congrArg Crypto.Baseline.Region.base (power_input c)).trans
        (known.input.trans (congrArg Crypto.Baseline.Region.base (power_input d)).symm)
    · have addr : (candidateArea c.cpu).base = (candidateArea d.cpu).base := by
        rw [candidate_address, candidate_address, known.stack]
      exact (congrArg Crypto.Baseline.Region.base (power_output c)).trans
        (addr.trans (congrArg Crypto.Baseline.Region.base (power_output d)).symm)
    · change (powerEntry base c.cpu).reg 11#5 = (powerEntry base d.cpu).reg 11#5
      exact congrArg Crypto.Baseline.Region.base ((power_exponent c).trans (power_exponent d).symm)
    · exact (exponent_value c setupS).trans (exponent_value d setupT).symm
    · change (powerEntry base c.cpu).reg 1#5 = (powerEntry base d.cpu).reg 1#5
      rw [power_link c, power_link d]
  obtain ⟨_, _, middle, count, p, q, valueP, valueQ⟩ := Crypto.BlsFpPow.RISCV64.Standard.paired same
  obtain ⟨s, powS, factS, _⟩ := restored_balance c setupS p valueP
  obtain ⟨t, powT, factT, _⟩ := restored_balance d setupT q valueQ
  have firstCount : prefixS.length ≤ 30 := by
    rw [setupS.event_count]
    decide +kernel
  refine ⟨s, t, prefixS ++ (middle ++ []), ?_,
    ⟨.block .sqrt (c.image .sqrt) (c.imagePlacement .sqrt) setupS (.power powS (.done s)),
      factS, fun r h => (powS.platform r h).trans (prefix_platform setupS r h)⟩, ?_⟩
  · simp only [List.length_append, List.length_nil, Nat.add_zero]
    omega
  · rw [samePrefix]
    exact ⟨.block .sqrt (d.image .sqrt) (d.imagePlacement .sqrt) setupT (.power powT (.done t)),
      factT, fun r h => (powT.platform r h).trans (prefix_platform setupT r h)⟩

theorem square_setup_public {base : Addr} {c d : Invocation base} {s t : CPU}
    (left : Powered c s) (right : Powered d t) :
    observations (squareArguments ++ [call 1]) s = observations (squareArguments ++ [call 1]) t := by
  have flow : PublicFlow [] s t := ⟨left.pc.trans right.pc.symm, by simp⟩
  apply observed_public flow
  decide +kernel

theorem square_child_public {base : Addr} {c d : Invocation base} {s t : CPU} (known : SamePublic c d)
    (left : Powered c s) (right : Powered d t) :
    PublicFlow Crypto.BlsFpMul.RISCV64.StandardCall.initialRegisters (squareEntry base s) (squareEntry base t) := by
  have a := square_entry left
  have b := square_entry right
  refine ⟨a.pc.trans b.pc.symm, ?_⟩
  intro r belongs
  simp only [Crypto.BlsFpMul.RISCV64.StandardCall.initialRegisters, List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact zero_agrees _ _
  · change (squareEntry base s).reg 1#5 = (squareEntry base t).reg 1#5
    rw [a.link, b.link]
  · change (squareEntry base s).reg 2#5 = (squareEntry base t).reg 2#5
    rw [a.stack, b.stack, known.stack]
  · change (squareEntry base s).reg 10#5 = (squareEntry base t).reg 10#5
    rw [a.left, b.left, candidate_address, candidate_address, known.stack]
  · change (squareEntry base s).reg 11#5 = (squareEntry base t).reg 11#5
    rw [a.right, b.right, candidate_address, candidate_address, known.stack]
  · change (squareEntry base s).reg 12#5 = (squareEntry base t).reg 12#5
    rw [a.result, b.result, square_address, square_address, known.stack]

end Crypto.BlsFpSqrt.RISCV64.Standard
