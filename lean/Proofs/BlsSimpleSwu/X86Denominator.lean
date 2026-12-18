import Proofs.BlsSimpleSwu.X86Start

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsFp6Mul (fromFp2 product reduced product_reduced add_reduced)
open EthLib.Cryptography.Bls.HashToCurve (Aprime Bprime Z)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

theorem first_square_ready (c : Initial fast base) : SquareReady base c.cpu (captured c.cpu) .input := by
  have h := (capture_state c)
  refine ⟨h, ?_⟩
  rw [Square.source, parameter_read c h]
  exact c.canonical

theorem scale_ready (c : Initial fast base)
    (w : Wrote base c.cpu (captured c.cpu) s .squareU 0 (Square.input.result c.cpu (captured c.cpu))) :
    MulReady base c.cpu s .scale := by
  refine ⟨w.toLocalState, ?_, ?_⟩
  · rw [Times.lhs, coefficient_read c w.toLocalState]
    exact encoded_reduced Z
  · rw [Times.rhs, w.result]
    exact product_reduced _ _

structure Scaled (base : Val) (origin current : Cpu) : Prop extends
    SquareReady base origin current .scaled where
  value : value origin current (.work 1) = scaled (parameter origin)

theorem after_scale (c : Initial fast base)
    (x : Wrote base c.cpu (captured c.cpu) s .squareU 0 (Square.input.result c.cpu (captured c.cpu)))
    (y : Wrote base c.cpu s t .scale 1 (Times.scale.result c.cpu s)) : Scaled base c.cpu t := by
  have eq := y.result
  rw [Times.result, Times.lhs, Times.rhs, coefficient_read c x.toLocalState, x.result,
    Square.result, Square.source, parameter_read c (capture_state c)] at eq
  refine ⟨⟨y.toLocalState, ?_⟩, eq⟩
  rw [Square.source, eq]
  exact product_reduced _ _

structure ToAdd (base : Val) (origin current : Cpu) : Prop extends AddReady base origin current where
  value : value origin current (.work 1) = scaled (parameter origin)
  square : X86_64.value origin current (.work 2) =
    product (scaled (parameter origin)) (scaled (parameter origin))

theorem after_square (c : Initial fast base) (x : Scaled base c.cpu s)
    (w : Wrote base c.cpu s t .squareZ 2 (Square.scaled.result c.cpu s)) : ToAdd base c.cpu t := by
  have val := (Wrote.other c.gate.geometry w (.work 1) (by decide)).trans x.value
  have square := w.result
  rw [Square.result, Square.source, x.value] at square
  refine ⟨⟨w.toLocalState, ?_, ?_⟩, val, square⟩
  · rw [square]; exact product_reduced _ _
  · rw [val]; exact product_reduced _ _

structure Denominator (base : Val) (origin current : Cpu) : Prop extends LocalState base origin current 109 where
  scale : value origin current (.work 1) = scaled (parameter origin)
  value : value origin current (.work 3) = denominator (scaled (parameter origin))

theorem after_add (c : Initial fast base) (x : ToAdd base c.cpu s)
    (w : Wrote base c.cpu s t .denom 3 (addResult c.cpu s)) : Denominator base c.cpu t := by
  refine ⟨w.toLocalState, (Wrote.other c.gate.geometry w (.work 1) (by decide)).trans x.value, ?_⟩
  rw [w.result, addResult, x.square, x.value, denominator]

def denominatorSteps (fast : Bool) : Nat :=
  10 + (4 + BlsFp2SquareStandard.X86_64.traceCount fast) + (4 + BlsFp2MulStandard.X86_64.traceCount fast) +
    (4 + BlsFp2SquareStandard.X86_64.traceCount fast) + (4 + BlsFp2AddStandard.X86_64.stepCount)

theorem paired_denominator (a b : Initial fast base) (same : SamePublic a.cpu b.cpu) :
    ∃ ev sa sb, ev.length ≤ denominatorSteps fast ∧
      Path fast base a.authority a.cpu ev sa ∧ Path fast base b.authority b.cpu ev sb ∧
      Denominator base a.cpu sa ∧ Denominator base b.cpu sb := by
  have ia := start_path a
  have ib := start_path b
  rw [← same.stack] at ib
  have start : (captureEvents base (a.cpu.regs.get .rsp)).length = 10 := rfl
  obtain ⟨e, _, _, en, ea, eb, ax, bx⟩ :=
    paired_square a.gate b.gate same (a.squares .input) (b.squares .input) (first_square_ready a) (first_square_ready b)
  obtain ⟨f, _, _, fn, fa, fb, ay, by'⟩ := paired_mul a.gate b.gate same (a.products .scale) (b.products .scale) (scale_ready a ax) (scale_ready b bx)
  have az := after_scale a ax ay
  have bz := after_scale b bx by'
  obtain ⟨g, _, _, gn, ga, gb, au, bu⟩ := paired_square a.gate b.gate same (a.squares .scaled) (b.squares .scaled) az.toSquareReady bz.toSquareReady
  have av := after_square a az au
  have bv := after_square b bz bu
  obtain ⟨h, sa, sb, hn, ha, hb, aw, bw⟩ := paired_add a.gate b.gate same a.sum b.sum av.toAddReady bv.toAddReady
  refine ⟨_,sa,sb, ?_, (((ia.append ea).append fa).append ga).append ha,
    (((ib.append eb).append fb).append gb).append hb, after_add a av aw, after_add b bv bw⟩
  simp only [List.length_append, start, denominatorSteps]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left en 10) fn) gn) hn

#print axioms first_square_ready
#print axioms scale_ready
#print axioms after_scale
#print axioms after_square
#print axioms after_add
#print axioms paired_denominator

end Crypto.BlsSimpleSwu.X86_64
