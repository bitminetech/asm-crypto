import Proofs.BlsSimpleSwu.ARMStart
import Proofs.BlsSimpleSwu.ARMSquare
import Proofs.BlsSimpleSwu.ARMMul
import Proofs.BlsSimpleSwu.ARMAdd

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp6Mul (fromFp2 product reduced product_reduced add_reduced)
open EthLib.Cryptography.Bls.HashToCurve (Aprime Bprime Z)

variable {base : Address} {s t : State}

def coefficient (i : Fin 3) : Value :=
  if i = 0 then fromFp2 Aprime else if i = 1 then fromFp2 Bprime else fromFp2 Z

theorem coefficient_read (c : Invocation base) (ctx : Context base c.cpu s) (i : Fin 3) :
    read (layout base c.cpu) s.mem (.coeff i) = coefficient i := by
  let op := Operand.coeff i
  have ok := Operand.valid (layout_valid c) op
  rw [Operand.area] at ok
  have kept := read_pair_same (m := s.mem) (n := c.cpu.mem) (addr := op.addr (layout base c.cpu)) ok
    (fun p h => ctx.keepsLiteral p ⟨.table, coeff_inside (layout_valid c) i
      (by rw [Operand.area]; exact h)⟩)
  unfold read
  rw [kept]
  fin_cases i
  · simpa [coefficient, op, Operand.addr, Operand.region, layout, Layout.tableArea,
      HMACSHA256.regionSlice] using c.constants.coeffA
  · exact c.constants.coeffB
  · exact c.constants.coeffZ

theorem first_square_ready (c : Invocation base) : SquareReady base c.cpu (captured c.cpu) .input := by
  have h := (entry_path c).2
  refine ⟨h, ?_⟩
  rw [Square.source, parameter_read c h.context]
  exact c.canonical

theorem scale_ready (c : Invocation base)
    (w : Wrote base c.cpu (captured c.cpu) s .squareU 0 (Square.input.result base c.cpu (captured c.cpu))) :
    MulReady base c.cpu s .scale := by
  refine ⟨w.toLocalState, ?_, ?_⟩
  · rw [Times.lhs, coefficient_read c w.context]
    exact encoded_reduced Z
  · rw [Times.rhs, w.value]
    exact product_reduced _ _

structure Scaled (base : Address) (origin current : State) : Prop extends
    SquareReady base origin current .scaled where
  value : read (layout base origin) current.mem (.work 1) = scaled (parameter origin)

theorem after_scale (c : Invocation base)
    (x : Wrote base c.cpu (captured c.cpu) s .squareU 0 (Square.input.result base c.cpu (captured c.cpu)))
    (y : Wrote base c.cpu s t .scale 1 (Times.scale.result base c.cpu s)) : Scaled base c.cpu t := by
  have eq := y.value
  rw [Times.result, Times.lhs, Times.rhs, coefficient_read c x.context, x.value,
    Square.result, Square.source, parameter_read c (entry_path c).2.context] at eq
  refine ⟨⟨y.toLocalState, ?_⟩, eq⟩
  rw [Square.source, eq]
  exact product_reduced _ _

structure ToAdd (base : Address) (origin current : State) : Prop extends AddReady base origin current where
  value : read (layout base origin) current.mem (.work 1) = scaled (parameter origin)
  square : read (layout base origin) current.mem (.work 2) =
    product (scaled (parameter origin)) (scaled (parameter origin))

theorem after_square (c : Invocation base) (x : Scaled base c.cpu s)
    (w : Wrote base c.cpu s t .squareZ 2 (Square.scaled.result base c.cpu s)) : ToAdd base c.cpu t := by
  have val := (w.other c (.work 1) (by decide)).trans x.value
  have square := w.value
  rw [Square.result, Square.source, x.value] at square
  refine ⟨⟨w.toLocalState, ?_, ?_⟩, val, square⟩
  · rw [square]; exact product_reduced _ _
  · rw [val]; exact product_reduced _ _

structure Denominator (base : Address) (origin current : State) : Prop extends LocalState base origin current 100 where
  scale : read (layout base origin) current.mem (.work 1) = scaled (parameter origin)
  value : read (layout base origin) current.mem (.work 3) = denominator (scaled (parameter origin))

theorem after_add (c : Invocation base) (x : ToAdd base c.cpu s)
    (w : Wrote base c.cpu s t .denom 3 (addResult base c.cpu s)) : Denominator base c.cpu t := by
  refine ⟨w.toLocalState, (w.other c (.work 1) (by decide)).trans x.value, ?_⟩
  rw [w.value, addResult, x.square, x.value, denominator]

def denominatorSteps :=
  11 + (3 + BlsFp2SquareStandard.ARM64.stepCount) + (4 + BlsFp2MulStandard.ARM64.code.length) +
    (3 + BlsFp2SquareStandard.ARM64.stepCount) + (4 + BlsFp2AddStandard.ARM64.stepCount)

theorem paired_denominator (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    ∃ sa sb ev, ev.length = denominatorSteps ∧
      LinkedExecution (imageAt base) a.cpu ev sa ∧ LinkedExecution (imageAt base) b.cpu ev sb ∧
      Denominator base a.cpu sa ∧ Denominator base b.cpu sb := by
  have ia := (entry_path a).1
  have ib := (entry_path b).1
  rw [← same.stack] at ib
  obtain ⟨_, _, e, en, ea, eb, ax, bx⟩ :=
    paired_square a b same (first_square_ready a) (first_square_ready b)
  obtain ⟨_, _, f, fn, fa, fb, ay, by'⟩ := paired_mul a b same (scale_ready a ax) (scale_ready b bx)
  have az := after_scale a ax ay
  have bz := after_scale b bx by'
  obtain ⟨_, _, g, gn, ga, gb, au, bu⟩ := paired_square a b same az.toSquareReady bz.toSquareReady
  have av := after_square a az au
  have bv := after_square b bz bu
  obtain ⟨sa, sb, h, hn, ha, hb, aw, bw⟩ := paired_add a b same av.toAddReady bv.toAddReady
  refine ⟨sa,sb,_, ?_, (((ia.append ea).append fa).append ga).append ha,
    (((ib.append eb).append fb).append gb).append hb, after_add a av aw, after_add b bv bw⟩
  simp only [List.length_append, capture_length, en, fn, gn, hn, denominatorSteps]

#print axioms coefficient_read
#print axioms first_square_ready
#print axioms scale_ready
#print axioms after_scale
#print axioms after_square
#print axioms after_add
#print axioms paired_denominator

end Crypto.BlsSimpleSwu.ARM64
