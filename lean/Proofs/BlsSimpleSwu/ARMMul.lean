import Proofs.BlsSimpleSwu.ARMMulAdmission
import Proofs.ARM64.ImportedScheduledGuarantees

set_option maxRecDepth 26000
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation runDecoded CPUProjection modeled_abi_of_projection)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp6Mul (product reduced fp2_mul toFp2 fromFp2)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul.ARM64 (packed_words packed_coefficients)
open Crypto.BlsFp12Mul.ARM64 (view view_mem readWords_view restore_linked_path)
open Crypto.BlsFp2MulStandard.ARM64 (clipped full_serial path_of_running linked allowedCode public_trace)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open EthLib.Base.ByteOrder (toLE_ofLE)
open Crypto.BlsFpNeg (ofLE_words)

variable {base : Address} {s t : State} {op : Times}

def Times.result (op : Times) (base : Address) (origin current : State) :=
  product (read (layout base origin) current.mem op.lhs) (read (layout base origin) current.mem op.rhs)

private theorem mul_result (a b : BlsFp2Add.Coefficients)
    (left : reduced a.values) (right : reduced b.values) :
    BlsFp2MulStandard.ethlibReference a.bytes b.bytes = product a.values b.values := by
  simp only [BlsFp2MulStandard.ethlibReference, BlsFp2Add.Coefficients.bytes, ofLE_words]
  change fromFp2 (toFp2 a.values * toFp2 b.values) = _
  rw [fp2_mul, encode_decode _ left, encode_decode _ right]

theorem encoded_pair (m : Arm64.Memory) (a : Address) :
    BlsFp2MulStandard.ARM64.encoded m a = (readFp2 m a).bytes := by
  simp only [BlsFp2MulStandard.ARM64.encoded, BlsFp2MulStandard.ARM64.encodeCoefficient,
    packed_words, ← ofLE_words, toLE_ofLE]
  rfl

theorem mul_step (c : Invocation base) (p : MulReady base c.cpu s op) :
    let child := clipped (mulInvocation c p)
    ∃ out events, LinkedExecution (imageAt base) (entered op.site s) events out ∧
      Replay (imageAt base .multiply) child.cpu BlsFp2MulStandard.ARM64.code events
        (runDecoded BlsFp2MulStandard.ARM64.code child.cpu) ∧ Wrote base c.cpu s out op.site op.target (op.result base c.cpu s) := by
  intro child
  let e := entered op.site s
  let childScope := BlsFp2MulStandard.ARM64.scope (mulAt base) e
  have arg := entered_effect op.site base s p.cursor.pc
  have geo := mul_geometry p
  have facts := full_serial child
  obtain ⟨events, walk⟩ := path_of_running child.pc child.codeLoaded facts.running
  obtain ⟨out, actual, restored, untouched⟩ :=
    restore_linked_path (linked walk allowedCode) e (show child.cpu = view childScope e from rfl)
  have path := embed_mul actual
  have before : CPUProjection child.cpu = CPUProjection e := rfl
  have after : CPUProjection (runDecoded BlsFp2MulStandard.ARM64.code child.cpu) =
      CPUProjection out := by rw [restored]; rfl
  have abi := modeled_abi_of_projection e child.cpu _ out before after facts.abi
  have returns := facts.returns
  have running := facts.running
  rw [restored] at returns running
  have exit : ChildExit op.site s out :=
    ⟨returns, abi.stack, running, congrFun abi.nonvolatile 1, congrFun abi.nonvolatile 2,
      congrFun abi.nonvolatile 3⟩
  have numeric := facts.answer
  rw [restored] at numeric
  change BlsFp2Mul.ARM64.values (view childScope out).mem (BlsFp2MulStandard.ARM64.result e).base =
    BlsFp2MulStandard.ethlibReference
      (BlsFp2MulStandard.ARM64.encoded (view childScope e).mem (BlsFp2MulStandard.ARM64.left e).base)
      (BlsFp2MulStandard.ARM64.encoded (view childScope e).mem (BlsFp2MulStandard.ARM64.right e).base) at numeric
  rw [geo.a, geo.b, geo.dst] at numeric
  simp only [BlsFp2Mul.ARM64.values, BlsFp2MulStandard.ARM64.encoded, BlsFp2MulStandard.ARM64.encodeCoefficient,
    view_mem, readWords_view] at numeric
  change BlsFp2Mul.ARM64.values out.mem ((Operand.work op.target).addr (layout base c.cpu)) =
    BlsFp2MulStandard.ethlibReference
      (BlsFp2MulStandard.ARM64.encoded e.mem (op.lhs.addr (layout base c.cpu)))
      (BlsFp2MulStandard.ARM64.encoded e.mem (op.rhs.addr (layout base c.cpu))) at numeric
  rw [packed_coefficients, encoded_pair, encoded_pair, arg.memory] at numeric
  refine ⟨out, events, path, walk, LocalState.write c p.toLocalState exit path
    (numeric.trans (mul_result _ _ p.lhs p.rhs)) ?_⟩
  intro a off away
  apply untouched
  rintro (dst | spill)
  · apply away
    rw [← geo.dst]
    exact dst
  · apply off
    apply child_inside c 384 (by decide)
    rw [← geo.scratch]
    exact spill

theorem paired_mul (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : MulReady base a.cpu s op) (hb : MulReady base b.cpu t op) :
    ∃ sa sb ev, ev.length = 4 + BlsFp2MulStandard.ARM64.code.length ∧
      LinkedExecution (imageAt base) s ev sa ∧ LinkedExecution (imageAt base) t ev sb ∧
      Wrote base a.cpu s sa op.site op.target (op.result base a.cpu s) ∧
      Wrote base b.cpu t sb op.site op.target (op.result base b.cpu t) := by
  have left := (LocalState.call (site := op.site) ha.toLocalState).1
  have right := (LocalState.call (site := op.site) hb.toLocalState).1
  have da := entered_effect op.site base s ha.cursor.pc
  have db := entered_effect op.site base t hb.cursor.pc
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 976#64) same.stack
  have pos := ha.cursor.stack.trans (work.trans hb.cursor.stack.symm)
  have publicArgs : PublicRegisters BlsFp2Mul.ARM64.publicEntry (entered op.site s) (entered op.site t) := by
    refine ⟨da.pc.trans db.pc.symm, da.stack.trans (pos.trans db.stack.symm), ?_⟩
    intro r member
    simp only [BlsFp2Mul.ARM64.publicEntry, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact (congrArg Region.base (mul_geometry ha).a).trans
        ((operand_same same op.lhs).trans (congrArg Region.base (mul_geometry hb).a).symm)
    · exact (congrArg Region.base (mul_geometry ha).b).trans
        ((operand_same same op.rhs).trans (congrArg Region.base (mul_geometry hb).b).symm)
    · exact (congrArg Region.base (mul_geometry ha).dst).trans
        ((operand_same same (.work op.target)).trans (congrArg Region.base (mul_geometry hb).dst).symm)
    · exact da.link.trans db.link.symm
  obtain ⟨u, e, pa, oa, sa⟩ := mul_step a ha
  obtain ⟨v, f, pb, ob, sb⟩ := mul_step b hb
  have pub : PublicRegisters BlsFp2Mul.ARM64.publicEntry
      (clipped (mulInvocation a ha)).cpu (clipped (mulInvocation b hb)).cpu :=
    ⟨publicArgs.pc, publicArgs.stack, fun i h => publicArgs.values i h⟩
  have sameTrace := public_trace (base := mulAt base) oa ob pub
  rw [← work] at right
  rw [← sameTrace] at pb
  refine ⟨u, v, _, ?_, left.append pa, right.append pb, sa, sb⟩
  rw [List.length_append, invoke_events_length, oa.event_count]
  cases op <;> rfl

#print axioms encoded_pair
#print axioms mul_step
#print axioms paired_mul

end Crypto.BlsSimpleSwu.ARM64
