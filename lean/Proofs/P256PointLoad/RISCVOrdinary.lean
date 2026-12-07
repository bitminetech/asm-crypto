import Proofs.P256PointLoad.RISCVReturnResult

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.RISCV64 (CPU Addr)

set_option maxRecDepth 22000
set_option maxHeartbeats 10000000

structure OrdinaryReturn {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  frame : ∃ body, Returned c.cpu body out
  functional : match reference (bytesAt c.cpu.mem (inputAt c.cpu).base) with
    | none => out.reg 10 = 5#64
    | some expected => out.reg 10 = 0#64 ∧ output_bytes out.mem (outputAt c.cpu).base = expected

theorem serial {base : Addr} (c : Invocation base) :
    ∃ events out, Native c c.cpu events out ∧ OrdinaryReturn c out := by
  let x := coordinateNumber c.cpu.mem (inputAt c.cpu).base false
  let y := coordinateNumber c.cpu.mem (inputAt c.cpu).base true
  have model := reference_at_bytes c.cpu.mem (inputAt c.cpu).base

  by_cases tag : c.cpu.mem.read8 (inputAt c.cpu).base = 4#8
  · by_cases ranges : x < prime ∧ y < prime
    · obtain ⟨_, _, parsing, start, engine, parsed⟩ := parse_accepted c tag ranges.1 ranges.2
      obtain ⟨_, _, calculations, ready, compared, values⟩ := compute_coordinates parsing engine start parsed
      obtain ⟨events, body, out, returned, frame, code, output⟩ := return_coordinates calculations ready compared values
      refine ⟨events, out, returned, ⟨⟨body, frame⟩, ?_⟩⟩
      rw [model]
      by_cases checking : onCurve x y = true
      · rw [if_pos ⟨tag, ranges.1, ranges.2, checking⟩]
        exact ⟨code.trans (if_pos checking), output⟩
      · rw [if_neg (fun h => checking h.2.2.2)]
        exact code.trans (if_neg checking)
    · have bad : ¬x < prime ∨ ¬y < prime := by
        by_cases xIn : x < prime
        · exact .inr fun yIn => ranges ⟨xIn, yIn⟩
        · exact .inl xIn
      obtain ⟨events, body, out, returned, frame, error⟩ := parse_rejected c tag bad
      refine ⟨events, out, returned, ⟨⟨body, frame⟩, ?_⟩⟩
      rw [model, if_neg (fun h => ranges ⟨h.2.1, h.2.2.1⟩)]
      exact error
  · obtain ⟨events, returned, frame, error⟩ := bad_tag_return c tag
    refine ⟨events, _, returned, ⟨⟨_, frame⟩, ?_⟩⟩
    rw [model, if_neg (fun h => tag h.1)]
    exact error

end Crypto.P256.PointLoad.RISCV64
