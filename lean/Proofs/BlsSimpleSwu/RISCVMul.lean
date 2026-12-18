import Proofs.BlsSimpleSwu.RISCVMulSerial

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (product reduced fp2_mul toFp2 fromFp2)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFp2MulStandard.RISCV64 (clipped trace trace_count traceCount public_trace)

variable {base : Addr} {s t : CPU} {op : Times}

def Times.result (op : Times) (origin current : CPU) :=
  product (read (layout origin) current.mem op.lhs) (read (layout origin) current.mem op.rhs)

private theorem mul_result (a b : BlsFp2Add.Coefficients)
    (left : reduced a.values) (right : reduced b.values) :
    BlsFp2MulStandard.ethlibReference a.bytes b.bytes = product a.values b.values := by
  simp only [BlsFp2MulStandard.ethlibReference, BlsFp2Add.Coefficients.bytes, ofLE_words]
  change fromFp2 (toFp2 a.values * toFp2 b.values) = _
  rw [fp2_mul, encode_decode _ left, encode_decode _ right]

theorem mul_step (c : Invocation base) (h : MulReady base c.cpu s op) :
    ∃ out, Path c.cpu (entered op.site base s) (trace (clipped (mulResources c h)).cpu) out ∧
      Wrote base c.cpu s out op.site op.target (op.result c.cpu s) := by
  let e := entered op.site base s
  have call := entered_effect op.site base s
  have start : e.pc = mulAt c.cpu.pc := by
    rw [c.pc, show e.pc = _ from call.pc]; cases op <;> rfl
  obtain ⟨out,run,res,kept⟩ := MulCall.serial (mulResources c h)
  have path := (embed_mul (entry := e) start run).withFixed res.platform.1 res.platform.2
  have done : ChildExit e out := child_exit res.returns res.stack res.saved
  refine ⟨out,path,LocalState.write c h.toLocalState done path ?_ ?_⟩
  · have value := res.value
    change (readFp2 out.mem (e.reg 12#5)).values =
      BlsFp2MulStandard.ethlibReference (readFp2 e.mem (e.reg 10#5)).bytes (readFp2 e.mem (e.reg 11#5)).bytes at value
    have dst : e.reg 12#5 = (Operand.work op.target).addr (layout c.cpu) :=
      congrArg Crypto.Baseline.Region.base (mul_target h)
    have lhs : e.reg 10#5 = op.lhs.addr (layout c.cpu) :=
      congrArg Crypto.Baseline.Region.base (mul_lhs h)
    have rhs : e.reg 11#5 = op.rhs.addr (layout c.cpu) :=
      congrArg Crypto.Baseline.Region.base (mul_rhs h)
    have mem : e.mem = s.mem := call.memory
    rw [dst, lhs, rhs, mem] at value
    exact value.trans (mul_result _ _ h.lhs h.rhs)
  · intro p off away
    apply kept
    rintro (dest | spill)
    · apply away
      rw [← mul_target h]
      exact dest
    · apply off
      apply child_inside c 304 (by decide)
      rw [← mul_stack h]
      exact spill

theorem paired_mul (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : MulReady base a.cpu s op) (hb : MulReady base b.cpu t op) :
    ∃ events outA outB, events.length ≤ 6 + traceCount ∧
      Path a.cpu s events outA ∧ Path b.cpu t events outB ∧
      Wrote base a.cpu s outA op.site op.target (op.result a.cpu s) ∧
      Wrote base b.cpu t outB op.site op.target (op.result b.cpu t) := by
  obtain ⟨front,len,left,right⟩ := invoke_path a b op.site ha.toLocalState hb.toLocalState
  obtain ⟨u,pa,sa⟩ := mul_step a ha
  obtain ⟨v,pb,sb⟩ := mul_step b hb
  have publicArgs : BlsFp2MulStandard.RISCV64.SamePublic (clipped (mulResources a ha)).cpu
      (clipped (mulResources b hb)).cpu := by
    refine ⟨rfl, entered_stack (site := op.site) same ha.cursor hb.cursor, ?_, ?_, ?_, (entered_effect op.site base s).link.trans (entered_effect op.site base t).link.symm⟩
    · change (entered op.site base s).reg 12#5 = (entered op.site base t).reg 12#5
      exact (congrArg Crypto.Baseline.Region.base (mul_target ha)).trans
        ((operand_same same (.work op.target)).trans (congrArg Crypto.Baseline.Region.base (mul_target hb)).symm)
    · change (entered op.site base s).reg 10#5 = (entered op.site base t).reg 10#5
      exact (congrArg Crypto.Baseline.Region.base (mul_lhs ha)).trans
        ((operand_same same op.lhs).trans (congrArg Crypto.Baseline.Region.base (mul_lhs hb)).symm)
    · change (entered op.site base s).reg 11#5 = (entered op.site base t).reg 11#5
      exact (congrArg Crypto.Baseline.Region.base (mul_rhs ha)).trans
        ((operand_same same op.rhs).trans (congrArg Crypto.Baseline.Region.base (mul_rhs hb)).symm)
  have agree := public_trace (clipped (mulResources a ha)) (clipped (mulResources b hb)) publicArgs
  rw [← agree] at pb
  refine ⟨_,u,v,?_,left.append pa,right.append pb,sa,sb⟩
  rw [List.length_append,trace_count]
  exact Nat.add_le_add_right len _

#print axioms mul_step
#print axioms paired_mul

end Crypto.BlsSimpleSwu.RISCV64
