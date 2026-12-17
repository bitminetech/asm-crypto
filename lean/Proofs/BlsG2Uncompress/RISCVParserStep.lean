import Proofs.BlsG2Uncompress.RISCVParserSaved
import Proofs.BlsG2Uncompress.RISCVFixed

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

structure WrapperReady (base : Addr) (s : CPU) : Prop where
  image : CodeLoadedAt base s
  grants : CodeGrants riscvInstructions base s

variable {base : Addr} {s t a b u v : CPU} {high : Bool}

theorem WrapperReady.advance (h : WrapperReady base s) (stable : Stable s t) : WrapperReady base t :=
  let pair := stable.wrapper h.image h.grants
  ⟨pair.1, pair.2⟩

def parsedState (high : Bool) (s : CPU) := execute [(parserSite high).branch] s

structure ParserEntry (base : Addr) (high : Bool) (s a : CPU) : Prop where
  regs : ParserAt base s a high
  stable : Stable s a
  anchors : Anchored s a

inductive ParserStep (base : Addr) (high : Bool) (a : CPU) : List (List Access) → CPU → Prop where
  | checked {first branch u}
      (run : ParserRun (parserTarget base) a first u)
      (parsed : Parsed a u)
      (route : Replay base u branch (parsedState high u))
      (length : branch.length = 1) :
      ParserStep base high a (first ++ branch) (parsedState high u)

theorem ParserStep.bound {events} (path : ParserStep base high a events u) :
    events.length ≤ parserLimit + 1 := by
  cases path with
  | checked run _ _ len =>
    rw [List.length_append, len]
    exact Nat.add_le_add_right run.bound _

theorem ParserStep.stable {events} (path : ParserStep base high a events u) : Stable a u := by
  cases path with
  | checked run _ route _ => exact run.stable.trans route.stable

theorem ParserStep.anchors {events} (path : ParserStep base high a events u)
    (entry : Anchored s a) : Anchored s u := by
  cases path with
  | checked _ parsed _ _ => exact (entry.parsed parsed).status _

theorem ParserStep.position {events} (path : ParserStep base high a events u)
    (entry : ParserAt base s a high) :
    u.pc = base + (if (Crypto.BlsFpFromBytes.reference (parserInput a)).isSome then
        (if high then 0x148#64 else 0x152#64) else 0x20e#64) := by
  cases path with
  | checked _ parsed _ _ => exact parsed.after_status entry

theorem ParserStep.outside {events} (path : ParserStep base high a events u) (p : Addr)
    (dst : ¬(Crypto.BlsFpFromBytes.StandardRISCV64.outputRegion a).Contains p)
    (stack : ¬(Crypto.BlsFpFromBytes.StandardRISCV64.stackRegion a).Contains p) :
    u.mem.cells p = a.mem.cells p := by
  cases path with
  | @checked _ _ out _ parsed _ _ =>
    rw [parsedState, (route_status _ _).memory]
    exact parsed.outside p dst stack

theorem ParserStep.value {events} (path : ParserStep base high a events u)
    {x} (good : Crypto.BlsFpFromBytes.reference (parserInput a) = some x) :
    (Crypto.BlsFpMul.RISCV64.readLimbs u.mem (a.reg 11#5)).bytes = x ∧
    (Crypto.BlsFpMul.RISCV64.readLimbs u.mem (a.reg 11#5)).value < Crypto.BlsFpNeg.modulus := by
  cases path with
  | checked _ parsed _ _ =>
    rw [parsedState, (route_status _ _).memory]
    exact parsed.value x good

theorem parser_step_paired (left : ParserEntry base high s a) (right : ParserEntry base high t b)
    (ps : FiniteParserPlacement base s) (pt : FiniteParserPlacement base t)
    (startS : WrapperReady base s) (startT : WrapperReady base t)
    (same : PublicFlow [0#5, 2#5, 9#5, 18#5, 19#5] s t)
    (bytes : parserInput a = parserInput b) :
    ∃ events u v, ParserStep base high a events u ∧ ParserStep base high b events v := by
  have sp := same.regs 2#5 (by decide)
  obtain ⟨_, u, v, _, runS, runT, okS, okT⟩ := parser_paired
    (finite_parser_caller left.regs ps left.stable) (finite_parser_caller right.regs pt right.stable)
    (by rw [left.regs.stack, right.regs.stack, sp])
    (by rw [left.regs.source, right.regs.source, sp])
    (by rw [left.regs.dest, right.regs.dest, sp])
    (left.regs.resume.trans right.regs.resume.symm) bytes
  have ea := startS.advance (left.stable.trans runS.stable)
  have eb := startT.advance (right.stable.trans runT.stable)
  have ua := left.anchors.parsed okS
  have ub := right.anchors.parsed okT
  have au := okS.pc.trans left.regs.resume
  have bv := okT.pc.trans right.regs.resume
  have flow : PublicFlow [0#5, 2#5, 9#5, 10#5, 18#5, 19#5] u v := by
    refine ⟨au.trans bv.symm, ?_⟩
    intro r hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · rw [ua.stack, ub.stack, sp]
    · rw [ua.input, ub.input, same.regs 9#5 (by decide)]
    · rw [okS.status, okT.status, bytes]
    · rw [ua.output, ub.output, same.regs 18#5 (by decide)]
    · rw [ua.header, ub.header, same.regs 19#5 (by decide)]
  obtain ⟨_, len, routeS, routeT, _⟩ := status_paired (parserSite high) u v au bv flow
    ea.image eb.image ea.grants eb.grants
  exact ⟨_, _, _, .checked runS okS routeS len, .checked runT okT routeT len⟩

#print axioms WrapperReady.advance
#print axioms ParserStep.bound
#print axioms ParserStep.stable
#print axioms ParserStep.anchors
#print axioms ParserStep.position
#print axioms ParserStep.outside
#print axioms ParserStep.value
#print axioms parser_step_paired

end Crypto.BlsG2Uncompress.RISCV64
