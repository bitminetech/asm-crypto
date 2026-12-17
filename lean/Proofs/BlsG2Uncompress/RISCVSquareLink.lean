import Proofs.BlsG2Uncompress.RISCVSquareAdmission
import Proofs.BlsG2Uncompress.RISCVFiniteStart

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


open Crypto.BlsFp2SquareStandard.RISCV64 (Resources SamePublic traceCount)
open Crypto.BlsFp6Neg (fp2_bytes_agree)

variable {x : Element}

def squareEntry (base : Addr) (s : CPU) := entered .square base s

theorem square_same (base : Addr) (sp : s.reg 2#5 = t.reg 2#5) :
    SamePublic (squareEntry base s) (squareEntry base t) := by
  have f := entered_effect .square base s
  have g := entered_effect .square base t
  unfold squareEntry
  exact ⟨f.pc.trans g.pc.symm, f.stack.trans (sp.trans g.stack.symm),
    f.second.trans ((congrArg (· + 192#64) sp).trans g.second.symm),
    f.first.trans (sp.trans g.first.symm), f.resume.trans g.resume.symm⟩

theorem Stable.memory {u v : CPU} (h : Stable s t) (before : u.mem = s.mem) (after : v.mem = t.mem) :
    Stable u v := by
  constructor
  · rw [before, after]; exact h.permissions
  · rw [before, after]; exact h.keeps_read
  · rw [before, after]; exact h.readonly_cell

theorem SquareInput.resources (h : SquareInput base s a x) (room : SquarePlacement (squareEntry base s)) :
    ∃ c : Resources (base + BitVec.ofInt 64 riscvSquareDelta), c.cpu = squareEntry base a := by
  have f := entered_effect .square base a
  apply room.resources (square_same base h.anchors.stack)
    (h.stable.memory (entered_effect .square base s).memory f.memory) f.pc
  apply coeffs_valid _ h.valid
  rw [squareEntry, f.memory, f.first]
  exact (congrArg (fun p => (readFp2 a.mem p).bytes) h.anchors.stack).trans h.value

theorem square_preserved (h : SquareCall a t) {u : CPU} (room : SquarePlacement u) (same : SamePublic a u) :
    readFp2 t.mem (a.reg 10#5) = readFp2 a.mem (a.reg 10#5) := by
  have src : Crypto.BlsFp2SquareStandard.RISCV64.input a = Crypto.BlsFp2SquareStandard.RISCV64.input u := by
    simp only [Crypto.BlsFp2SquareStandard.RISCV64.input, show a.reg 10 = u.reg 10 from same.input]
  have dst : Crypto.BlsFp2SquareStandard.RISCV64.destination a = Crypto.BlsFp2SquareStandard.RISCV64.destination u := by
    simp only [Crypto.BlsFp2SquareStandard.RISCV64.destination, show a.reg 11 = u.reg 11 from same.result]
  have stack : Crypto.BlsFp2SquareStandard.RISCV64.stack a = Crypto.BlsFp2SquareStandard.RISCV64.stack u := by
    simp only [Crypto.BlsFp2SquareStandard.RISCV64.stack, show a.reg 2 = u.reg 2 from same.stack]
  apply fp2_bytes_agree _ _ (show (Crypto.BlsFp2SquareStandard.RISCV64.input a).Valid by rw [src]; exact room.inputValid)
  intro p within
  change (Crypto.BlsFp2SquareStandard.RISCV64.input a).Contains p at within
  rw [src] at within
  apply h.outside
  rintro (out | spill)
  · exact room.inputAlias p ⟨dst ▸ out, within⟩
  · exact room.stackSepInput p ⟨stack ▸ spill, within⟩

structure CubeInput (base : Addr) (s t : CPU) (x : Element) : Prop where
  pc : t.pc = base + 0x15a#64
  ready : WrapperReady base t
  anchors : Anchored s t
  stable : Stable s t
  fixed : Fixed s t
  value : (readFp2 t.mem (s.reg 2#5)).bytes = x
  square : (readFp2 t.mem (s.reg 2#5 + 192#64)).bytes = squared x
  valid : Crypto.BlsG2Neg.ValidCoordinate x

inductive SquareStep (base : Addr) (s : CPU) : List (List Access) → CPU → Prop where
  | run {head t} (prefixRun : Replay base s head (squareEntry base s))
      (call : SquareCall (squareEntry base s) t) :
      SquareStep base s (head ++ squareEvents (squareEntry base s)) t

theorem SquareStep.effect (step : SquareStep base a events t)
    (h : SquareInput base s a x) (room : SquarePlacement (squareEntry base s)) :
    CubeInput base s t x := by
  cases step with
  | run path call =>
    have f := entered_effect .square base a
    have stable := path.stable.trans call.stable
    have input : (squareEntry base a).reg 10#5 = s.reg 2#5 := f.first.trans h.anchors.stack
    have output : (squareEntry base a).reg 11#5 = s.reg 2#5 + 192#64 :=
      f.second.trans (congrArg (· + 192#64) h.anchors.stack)
    have read : (readFp2 (squareEntry base a).mem ((squareEntry base a).reg 10#5)).bytes = x := by
      rw [input, show (squareEntry base a).mem = a.mem from f.memory]
      exact h.value
    refine ⟨call.pc.trans f.resume, h.ready.advance stable, (h.anchors.enter .square base).trans call.anchors,
      h.stable.trans stable, h.fixed.trans (Fixed.trans (path.fixed h.ready.image) call.fixed), ?_, ?_, h.valid⟩
    · rw [← input, square_preserved call room (square_same base h.anchors.stack)]
      exact read
    · rw [← output, call.value, read]
      rfl

theorem square_paired (ha : SquareInput base s a x) (hb : SquareInput base t b x)
    (left : SquarePlacement (squareEntry base s)) (right : SquarePlacement (squareEntry base t))
    (stack : s.reg 2#5 = t.reg 2#5) :
    ∃ ev u v, ev.length ≤ 5 + traceCount ∧ SquareStep base a ev u ∧ SquareStep base b ev v ∧
      CubeInput base s u x ∧ CubeInput base t v x := by
  obtain ⟨head, bound, pa, pb⟩ := invoke_paired .square a b ha.pc hb.pc ha.ready.image hb.ready.image
    ha.ready.grants hb.ready.grants
  obtain ⟨ca, ea⟩ := ha.resources left
  obtain ⟨cb, eb⟩ := hb.resources right
  have same : SamePublic ca.cpu cb.cpu := by
    rw [ea, eb]
    exact square_same base (ha.anchors.stack.trans (stack.trans hb.anchors.stack.symm))
  have eq := square_public ca cb same
  obtain ⟨u, hu⟩ := run_square ca
  obtain ⟨v, hv⟩ := run_square cb
  rw [ea, eb] at eq
  rw [ea] at hu
  rw [eb] at hv
  have xstep := SquareStep.run pa hu
  have ystep := SquareStep.run pb hv
  rw [← eq] at ystep
  exact ⟨_, u, v, by rw [List.length_append, square_length]; exact Nat.add_le_add_right bound _,
    xstep, ystep, xstep.effect ha left, ystep.effect hb right⟩

#print axioms square_same
#print axioms Stable.memory
#print axioms SquareInput.resources
#print axioms square_preserved
#print axioms SquareStep.effect
#print axioms square_paired

end Crypto.BlsG2Uncompress.RISCV64
