import Proofs.BlsSimpleSwu.ARMAddAdmission

set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp6Mul (add reduced fp2_add fromFp2 toFp2)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.BlsFp2AddStandard.ARM64 (Routes left right dst memInput values run result_state
  output_word outside_result preserved paired_trace publicEntry stepCount)

variable {base : Address} {s t : State}

def addResult (base : Address) (origin current : State) :=
  add (read (layout base origin) current.mem (.work 2)) (read (layout base origin) current.mem (.work 1))

private theorem add_result (a b : BlsFp2Add.Coefficients)
    (left : reduced a.values) (right : reduced b.values) :
    BlsFp2AddStandard.ethlibReference a.bytes b.bytes = add a.values b.values := by
  simp only [BlsFp2AddStandard.ethlibReference, BlsFp2AddStandard.toFp2, BlsFp2Add.Coefficients.bytes,
    BlsFpNeg.ofLE_words]
  change fromFp2 (toFp2 a.values + toFp2 b.values) = _
  rw [fp2_add, encode_decode _ left, encode_decode _ right]

theorem add_value {location : Address} (child : BlsFp2AddStandard.ARM64.Call location)
    (r : Routes child) :
    (readFp2 (BlsFp2AddStandard.ARM64.finish location child.cpu).mem (dst child.cpu).base).values =
      BlsFp2AddStandard.ethlibReference (readFp2 child.cpu.mem (left child.cpu).base).bytes
        (readFp2 child.cpu.mem (right child.cpu).base).bytes := by
  have numeric : values (BlsFp2AddStandard.ARM64.finish location child.cpu).mem (dst child.cpu) =
      BlsFp2AddStandard.ethlibReference (memInput left child.cpu) (memInput right child.cpu) := by
    unfold values memInput
    rw [output_word child r.lowReady r.highReady false, output_word child r.lowReady r.highReady true]
    exact Prod.ext
      (BlsFpAdd.residues_ethlib _ _ (child.canonicalLeft false) (child.canonicalRight false))
      (BlsFpAdd.residues_ethlib _ _ (child.canonicalLeft true) (child.canonicalRight true))
  simp only [values, memInput, (add_lanes _).1, (add_lanes _).2] at numeric
  exact numeric

theorem add_step (c : Invocation base) (p : AddReady base c.cpu s) :
    let out := BlsFp2AddStandard.ARM64.finish (addAt base) (entered .denom s)
    ∃ r : Routes (addInvocation c p), LinkedExecution (imageAt base) (entered .denom s) r.observations out ∧
      Wrote base c.cpu s out .denom 3 (addResult base c.cpu s) := by
  intro out
  let child := addInvocation c p
  let e := entered .denom s
  have arg := entered_effect .denom base s p.cursor.pc
  have geo := add_geometry p
  obtain ⟨r, act⟩ := run child
  have path : LinkedExecution (imageAt base) e r.observations out := embed_add act
  obtain ⟨live, ret, sp, _⟩ := result_state child r.lowReady r.highReady
  have regs := preserved child r.lowReady r.highReady
  have exit : ChildExit .denom s out :=
    ⟨ret, sp, live, regs.regs 19#5 (by decide), regs.regs 20#5 (by decide), regs.regs 21#5 (by decide)⟩
  have numeric := add_value child r
  change (readFp2 out.mem (dst e).base).values =
    BlsFp2AddStandard.ethlibReference (readFp2 e.mem (left e).base).bytes (readFp2 e.mem (right e).base).bytes at numeric
  rw [geo.out, geo.a, geo.b, arg.memory] at numeric
  refine ⟨r, path, LocalState.write c p.toLocalState exit path
    (numeric.trans (add_result _ _ p.lhs p.rhs)) ?_⟩
  intro a off away
  apply outside_result child r.lowReady r.highReady a
  · rw [← geo.out] at away
    exact away
  · intro hit
    apply off
    apply child_inside c 48 (by decide)
    change (BlsFp2AddStandard.ARM64.frame e).Contains a at hit
    rw [geo.scratch] at hit
    exact hit

theorem paired_add (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : AddReady base a.cpu s) (hb : AddReady base b.cpu t) :
    ∃ sa sb ev, ev.length = 4 + stepCount ∧
      LinkedExecution (imageAt base) s ev sa ∧ LinkedExecution (imageAt base) t ev sb ∧
      Wrote base a.cpu s sa .denom 3 (addResult base a.cpu s) ∧
      Wrote base b.cpu t sb .denom 3 (addResult base b.cpu t) := by
  have ia := (LocalState.call (site := .denom) ha.toLocalState).1
  have ib := (LocalState.call (site := .denom) hb.toLocalState).1
  have da := entered_effect .denom base s ha.cursor.pc
  have db := entered_effect .denom base t hb.cursor.pc
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 976#64) same.stack
  have pos := ha.cursor.stack.trans (work.trans hb.cursor.stack.symm)
  have publicArgs : PublicRegisters publicEntry (entered .denom s) (entered .denom t) := by
    refine ⟨da.pc.trans db.pc.symm, da.stack.trans (pos.trans db.stack.symm), ?_⟩
    intro r member
    simp only [publicEntry, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact da.first.trans ((congrArg (· + 192#64) pos).trans db.first.symm)
    · exact da.second.trans ((congrArg (· + 96#64) pos).trans db.second.symm)
    · exact da.third.trans ((congrArg (· + 288#64) pos).trans db.third.symm)
    · exact da.link.trans db.link.symm
  obtain ⟨ra, pa, sa⟩ := add_step a ha
  obtain ⟨rb, pb, sb⟩ := add_step b hb
  have sameTrace := paired_trace ra rb publicArgs
  rw [← work] at ib
  rw [← sameTrace] at pb
  refine ⟨_, _, _, ?_, ia.append pa, ib.append pb, sa, sb⟩
  rw [List.length_append, invoke_events_length, ra.count]
  rfl

#print axioms add_value
#print axioms add_step
#print axioms paired_add

end Crypto.BlsSimpleSwu.ARM64
