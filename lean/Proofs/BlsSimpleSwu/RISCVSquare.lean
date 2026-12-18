import Proofs.BlsSimpleSwu.RISCVSquareSerial

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (product reduced fp2_mul toFp2 fromFp2)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFp2SquareStandard.RISCV64 (clipped trace trace_count traceCount public_trace)

variable {base : Addr} {s t : CPU} {op : Square}

private theorem square_result (x : BlsFp2Add.Coefficients) (canonical : reduced x.values) :
    BlsFp2SquareStandard.ethlibReference x.bytes = product x.values x.values := by
  simp only [BlsFp2SquareStandard.ethlibReference, BlsFp2Add.Coefficients.bytes,
    BlsFpNeg.ofLE_words, fp2_mul]
  change product (BlsFp6Mul.fromFp2 (BlsFp6Mul.toFp2 x.values))
    (BlsFp6Mul.fromFp2 (BlsFp6Mul.toFp2 x.values)) = _
  rw [encode_decode _ canonical]

def Square.result (op : Square) (origin current : CPU) :=
  let x := read (layout origin) current.mem op.source
  product x x

theorem square_step (c : Invocation base) (h : SquareReady base c.cpu s op) :
    ∃ out, Path c.cpu (entered op.site base s) (trace (clipped (squareResources c h)).cpu) out ∧
      Wrote base c.cpu s out op.site op.target (op.result c.cpu s) := by
  let e := entered op.site base s
  have call := entered_effect op.site base s
  have start : e.pc = squareAt c.cpu.pc := by
    rw [c.pc, show e.pc = _ from call.pc]; cases op <;> rfl
  obtain ⟨out,run,res,kept⟩ := SquareCall.serial (squareResources c h)
  have path := (embed_square (entry := e) start run).withFixed res.platform.1 res.platform.2
  have done : ChildExit e out := child_exit res.returns res.stack res.saved
  refine ⟨out,path,LocalState.write c h.toLocalState done path ?_ ?_⟩
  · have value := res.value
    change (readFp2 out.mem (e.reg 11#5)).values =
      BlsFp2SquareStandard.ethlibReference (readFp2 e.mem (e.reg 10#5)).bytes at value
    have dst : e.reg 11#5 = (Operand.work op.target).addr (layout c.cpu) :=
      congrArg Crypto.Baseline.Region.base (square_target h)
    have source : e.reg 10#5 = op.source.addr (layout c.cpu) :=
      congrArg Crypto.Baseline.Region.base (square_source h)
    have mem : e.mem = s.mem := call.memory
    rw [dst, source, mem] at value
    exact value.trans (square_result _ h.canonical)
  · intro p off away
    apply kept
    rintro (dest | spill)
    · apply away
      rw [← square_target h]
      exact dest
    · apply off
      apply child_inside c 384 (by decide)
      rw [← square_stack h]
      exact spill

theorem paired_square (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : SquareReady base a.cpu s op) (hb : SquareReady base b.cpu t op) :
    ∃ events outA outB, events.length ≤ 6 + traceCount ∧
      Path a.cpu s events outA ∧ Path b.cpu t events outB ∧
      Wrote base a.cpu s outA op.site op.target (op.result a.cpu s) ∧
      Wrote base b.cpu t outB op.site op.target (op.result b.cpu t) := by
  obtain ⟨front,len,left,right⟩ := invoke_path a b op.site ha.toLocalState hb.toLocalState
  obtain ⟨u,pa,sa⟩ := square_step a ha
  obtain ⟨v,pb,sb⟩ := square_step b hb
  have publicArgs : BlsFp2SquareStandard.RISCV64.SamePublic (clipped (squareResources a ha)).cpu
      (clipped (squareResources b hb)).cpu := by
    refine ⟨rfl, entered_stack (site := op.site) same ha.cursor hb.cursor, ?_, ?_, (entered_effect op.site base s).link.trans (entered_effect op.site base t).link.symm⟩
    · change (entered op.site base s).reg 11#5 = (entered op.site base t).reg 11#5
      exact (congrArg Crypto.Baseline.Region.base (square_target ha)).trans
        ((operand_same same (.work op.target)).trans (congrArg Crypto.Baseline.Region.base (square_target hb)).symm)
    · change (entered op.site base s).reg 10#5 = (entered op.site base t).reg 10#5
      exact (congrArg Crypto.Baseline.Region.base (square_source ha)).trans
        ((operand_same same op.source).trans (congrArg Crypto.Baseline.Region.base (square_source hb)).symm)
  have agree := public_trace (clipped (squareResources a ha)) (clipped (squareResources b hb)) publicArgs
  rw [← agree] at pb
  refine ⟨_,u,v,?_,left.append pa,right.append pb,sa,sb⟩
  rw [List.length_append,trace_count]
  exact Nat.add_le_add_right len _

#print axioms square_step
#print axioms paired_square

end Crypto.BlsSimpleSwu.RISCV64
