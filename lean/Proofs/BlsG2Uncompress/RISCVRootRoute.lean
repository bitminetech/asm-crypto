import Proofs.BlsG2Uncompress.RISCVRootEntry

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.BlsFp2Sqrt.RISCV64 (instructionBound accepted inputValue Shared)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {x : Element}

def afterRoot (s : CPU) := execute [StatusSite.sqrt.branch] s
def rootChoice (x : Element) := BlsFp2Sqrt.reference (rhs x)

inductive RootStep (base : Addr) (s : CPU) : List (List Access) → CPU → Prop where
  | run {head mid tail t} (start : Replay base s head (rootEntry base s))
      (call : RootCall (rootPC base) (rootEntry base s) mid t)
      (branch : Replay base t tail (afterRoot t)) :
      RootStep base s (head ++ mid ++ tail) (afterRoot t)

structure RootResult (base : Addr) (s t : CPU) (x : Element) : Prop where
  pc : t.pc = base + (if (rootChoice x).isSome then 0x17e#64 else 0x20e#64)
  ready : WrapperReady base t
  anchors : Anchored s t
  stable : Stable s t
  fixed : Fixed s t
  value : (readFp2 t.mem (s.reg 2#5)).bytes = x
  root : ∀ y, rootChoice x = some y → (readFp2 t.mem (s.reg 2#5 + 96#64)).bytes = packed y
  valid : Crypto.BlsG2Neg.ValidCoordinate x

theorem RootStep.effect (path : RootStep base a events t) (h : RootInput base s a x)
    (room : RootRoom base s) (space : FiniteParserPlacement base s) : RootResult base s t x := by
  cases path with
  | @run _ _ _ u start call branch =>
    have result := route_status .sqrt u
    have stable := start.stable.trans (root_stable call.path)
    have fixed := Fixed.trans (start.fixed h.ready.image) call.fixed
    have saved := (h.anchors.enter .sqrt base).trans call.anchors
    have ready := h.ready.advance stable
    have done : Anchored s (afterRoot u) := saved.trans
      ⟨result.stack, result.input, result.output, result.header⟩
    refine ⟨?_, ready.advance branch.stable, done, (h.stable.trans stable).trans branch.stable,
      (h.fixed.trans fixed).trans (branch.fixed ready.image), ?_, ?_, h.valid⟩
    · rw [afterRoot, result.pc, call.pc, (root_arguments base a).2.2.2.1, call.status, h.argument,
        rootChoice, BitVec.add_assoc]
      cases (BlsFp2Sqrt.reference (rhs x)).isSome <;> rfl
    · rw [afterRoot, result.memory]
      exact call.keeps_x h room space
    · intro y found
      have value := call.value y (by rw [h.argument]; exact found)
      rw [(root_arguments base a).2.2.1, h.anchors.stack] at value
      rw [afterRoot, result.memory]
      exact value

theorem root_paired (ha : RootInput base s a x) (hb : RootInput base t b x)
    (roomA : RootRoom base s) (roomB : RootRoom base t)
    (spaceA : FiniteParserPlacement base s) (spaceB : FiniteParserPlacement base t)
    (same : ParsePublic s t) :
    ∃ ev u v, ev.length ≤ 5 + instructionBound + 1 ∧ RootStep base a ev u ∧ RootStep base b ev v ∧
      RootResult base s u x ∧ RootResult base t v x := by
  obtain ⟨head, bound, pa, pb⟩ := invoke_paired .sqrt a b ha.pc hb.pc ha.ready.image hb.ready.image
    ha.ready.grants hb.ready.grants
  obtain ⟨ca, ea⟩ := ha.resources roomA
  obtain ⟨cb, eb⟩ := hb.resources roomB
  have sp := same.flow.regs 2#5 (by decide)
  obtain ⟨spa, srca, dsta, ra, _⟩ := root_arguments base a
  obtain ⟨spb, srcb, dstb, rb, _⟩ := root_arguments base b
  have stack := ha.anchors.stack.trans (sp.trans hb.anchors.stack.symm)
  have share : Shared ca cb := by
    constructor <;> rw [ea, eb]
    · exact srca.trans ((congrArg (· + 192#64) stack).trans srcb.symm)
    · exact dsta.trans ((congrArg (· + 96#64) stack).trans dstb.symm)
    · exact spa.trans (stack.trans spb.symm)
    · exact ra.trans rb.symm
    · have ia : inputValue (rootEntry base a) = rhs x := ha.argument
      have ib : inputValue (rootEntry base b) = rhs x := hb.argument
      rw [accepted, accepted, ia, ib]
  obtain ⟨mid, u, v, n, left, right⟩ := run_root_pair ca cb share
  rw [ea] at left
  rw [eb] at right
  have ua := (ha.anchors.enter .sqrt base).trans left.anchors
  have ub := (hb.anchors.enter .sqrt base).trans right.anchors
  have au := left.pc.trans ra
  have bv := right.pc.trans rb
  have flow : PublicFlow [0#5, 2#5, 9#5, 10#5, 18#5, 19#5] u v := by
    refine ⟨au.trans bv.symm, ?_⟩
    intro r hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · rw [ua.stack, ub.stack, sp]
    · rw [ua.input, ub.input, same.flow.regs 9#5 (by decide)]
    · rw [left.status, right.status, ha.argument, hb.argument]
    · rw [ua.output, ub.output, same.flow.regs 18#5 (by decide)]
    · rw [ua.header, ub.header, same.flow.regs 19#5 (by decide)]
  have readyA := ha.ready.advance (pa.stable.trans (root_stable left.path))
  have readyB := hb.ready.advance (pb.stable.trans (root_stable right.path))
  obtain ⟨_, len, sa, sb, _⟩ := status_paired .sqrt u v au bv flow
    readyA.image readyB.image readyA.grants readyB.grants
  have xs := RootStep.run pa left sa
  have ys := RootStep.run pb right sb
  exact ⟨_, _, _, by rw [List.length_append, List.length_append, len]; exact Nat.add_le_add_right (Nat.add_le_add bound n) _,
    xs, ys, xs.effect ha roomA spaceA, ys.effect hb roomB spaceB⟩

#print axioms RootStep.effect
#print axioms root_paired

end Crypto.BlsG2Uncompress.RISCV64
