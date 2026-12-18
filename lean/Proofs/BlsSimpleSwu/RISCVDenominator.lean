import Proofs.BlsSimpleSwu.RISCVStart
import Proofs.BlsSimpleSwu.RISCVSquare
import Proofs.BlsSimpleSwu.RISCVMul
import Proofs.BlsSimpleSwu.RISCVAdd

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp6Mul (fromFp2 product reduced product_reduced add_reduced)
open EthLib.Cryptography.Bls.HashToCurve (Aprime Bprime Z)

variable {base : Addr} {s t : CPU}

def coefficient (i : Fin 3) : Value :=
  if i = 0 then fromFp2 Aprime else if i = 1 then fromFp2 Bprime else fromFp2 Z

theorem coefficient_read (c : Invocation base) (ctx : Context c.cpu s) (i : Fin 3) :
    read (layout c.cpu) s.mem (.coeff i) = coefficient i := by
  let op := Operand.coeff i
  have ok := Operand.valid (layout_valid c.toResources) op
  rw [Operand.area] at ok
  have kept := read_pair_same (m := s.mem) (n := c.cpu.mem) (addr := op.addr (layout c.cpu)) ok
    (fun p h => ctx.shared p (.inr (.inr ⟨.table, coeff_inside (layout_valid c.toResources) i
      (by rw [Operand.area]; exact h)⟩)))
  unfold read
  rw [kept]
  fin_cases i
  · simpa [coefficient, op, Operand.addr, Operand.region, layout, Layout.tableArea,
      HMACSHA256.regionSlice] using c.constants.coeffA
  · exact c.constants.coeffB
  · exact c.constants.coeffZ

theorem first_square_ready (c : Invocation base) : SquareReady base c.cpu (captured c.cpu) .input := by
  have h := (capture_state c)
  refine ⟨h, ?_⟩
  rw [Square.source, parameter_read c h.context]
  exact c.canonical

theorem scale_ready (c : Invocation base)
    (w : Wrote base c.cpu (captured c.cpu) s .squareU 0 (Square.input.result c.cpu (captured c.cpu))) :
    MulReady base c.cpu s .scale := by
  refine ⟨w.toLocalState, ?_, ?_⟩
  · rw [Times.lhs, coefficient_read c w.context]
    exact encoded_reduced Z
  · rw [Times.rhs, w.value]
    exact product_reduced _ _

structure Scaled (base : Addr) (origin current : CPU) : Prop extends
    SquareReady base origin current .scaled where
  value : read (layout origin) current.mem (.work 1) = scaled (parameter origin)

theorem after_scale (c : Invocation base)
    (x : Wrote base c.cpu (captured c.cpu) s .squareU 0 (Square.input.result c.cpu (captured c.cpu)))
    (y : Wrote base c.cpu s t .scale 1 (Times.scale.result c.cpu s)) : Scaled base c.cpu t := by
  have eq := y.value
  rw [Times.result, Times.lhs, Times.rhs, coefficient_read c x.context, x.value,
    Square.result, Square.source, parameter_read c (capture_state c).context] at eq
  refine ⟨⟨y.toLocalState, ?_⟩, eq⟩
  rw [Square.source, eq]
  exact product_reduced _ _

structure ToAdd (base : Addr) (origin current : CPU) : Prop extends AddReady base origin current where
  value : read (layout origin) current.mem (.work 1) = scaled (parameter origin)
  square : read (layout origin) current.mem (.work 2) =
    product (scaled (parameter origin)) (scaled (parameter origin))

theorem after_square (c : Invocation base) (x : Scaled base c.cpu s)
    (w : Wrote base c.cpu s t .squareZ 2 (Square.scaled.result c.cpu s)) : ToAdd base c.cpu t := by
  have val := (w.other c (.work 1) (by decide)).trans x.value
  have square := w.value
  rw [Square.result, Square.source, x.value] at square
  refine ⟨⟨w.toLocalState, ?_, ?_⟩, val, square⟩
  · rw [square]; exact product_reduced _ _
  · rw [val]; exact product_reduced _ _

structure Denominator (base : Addr) (origin current : CPU) : Prop extends LocalState base origin current 106 where
  scale : read (layout origin) current.mem (.work 1) = scaled (parameter origin)
  value : read (layout origin) current.mem (.work 3) = denominator (scaled (parameter origin))

theorem after_add (c : Invocation base) (x : ToAdd base c.cpu s)
    (w : Wrote base c.cpu s t .denom 3 (addResult c.cpu s)) : Denominator base c.cpu t := by
  refine ⟨w.toLocalState, (w.other c (.work 1) (by decide)).trans x.value, ?_⟩
  rw [w.value, addResult, x.square, x.value, denominator]

def denominatorSteps :=
  18 + (6 + BlsFp2SquareStandard.RISCV64.traceCount) + (6 + BlsFp2MulStandard.RISCV64.traceCount) +
    (6 + BlsFp2SquareStandard.RISCV64.traceCount) + (6 + BlsFp2AddStandard.RISCV64.stepCount)

theorem paired_denominator (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    ∃ ev sa sb, ev.length ≤ denominatorSteps ∧
      Path a.cpu a.cpu ev sa ∧ Path b.cpu b.cpu ev sb ∧
      Denominator base a.cpu sa ∧ Denominator base b.cpu sb := by
  obtain ⟨entry,start,first,second,_,_⟩ := start_pair a b same.stack
  have ia := wrapper_path a first (initial_context _)
  have ib := wrapper_path b second (initial_context _)
  obtain ⟨e, _, _, en, ea, eb, ax, bx⟩ :=
    paired_square a b same (first_square_ready a) (first_square_ready b)
  obtain ⟨f, _, _, fn, fa, fb, ay, by'⟩ := paired_mul a b same (scale_ready a ax) (scale_ready b bx)
  have az := after_scale a ax ay
  have bz := after_scale b bx by'
  obtain ⟨g, _, _, gn, ga, gb, au, bu⟩ := paired_square a b same az.toSquareReady bz.toSquareReady
  have av := after_square a az au
  have bv := after_square b bz bu
  obtain ⟨h, sa, sb, hn, ha, hb, aw, bw⟩ := paired_add a b same av.toAddReady bv.toAddReady
  refine ⟨_,sa,sb, ?_, (((ia.append ea).append fa).append ga).append ha,
    (((ib.append eb).append fb).append gb).append hb, after_add a av aw, after_add b bv bw⟩
  simp only [List.length_append, start, denominatorSteps]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left en 18) fn) gn) hn

#print axioms coefficient_read
#print axioms first_square_ready
#print axioms scale_ready
#print axioms after_scale
#print axioms after_square
#print axioms after_add
#print axioms paired_denominator

end Crypto.BlsSimpleSwu.RISCV64
