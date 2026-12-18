import Proofs.BlsSimpleSwu.RISCVAddAdmission

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.BlsFp6Mul (add reduced fp2_add fromFp2 toFp2)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFp2AddStandard (ethlibReference ethlib_agreement)
open Crypto.BlsFp2AddStandard.RISCV64 (native trace laneLow laneHigh lane coefficients
  coefficientValues left right destination serial_result serial_words sumLane native_path
  public_trace stepCount trace_size)
open EthLib.Base.ByteOrder (ofLE)

variable {base : Addr} {s t : CPU}

def addResult (origin current : CPU) :=
  add (read (layout origin) current.mem (.work 2)) (read (layout origin) current.mem (.work 1))

private theorem add_result (a b : BlsFp2Add.Coefficients)
    (left : reduced a.values) (right : reduced b.values) :
    BlsFp2AddStandard.ethlibReference a.bytes b.bytes = add a.values b.values := by
  simp only [BlsFp2AddStandard.ethlibReference, BlsFp2AddStandard.toFp2, BlsFp2Add.Coefficients.bytes,
    BlsFpNeg.ofLE_words]
  change fromFp2 (toFp2 a.values + toFp2 b.values) = _
  rw [fp2_add, encode_decode _ left, encode_decode _ right]

theorem add_value (c : BlsFp2AddStandard.RISCV64.Resources base) :
    (readFp2 (native c.cpu).mem (destination c.cpu).base).values =
      ethlibReference (readFp2 c.cpu.mem (left c.cpu).base).bytes
        (readFp2 c.cpu.mem (right c.cpu).base).bytes := by
  let out := native c.cpu
  have serial := serial_result c
  have words (hi : Bool) : readLimbs out.mem (lane (destination c.cpu) hi).base = sumLane c.cpu hi := by
    unfold out; rw [serial.mem]
    exact serial_words _ _
  have canonical (r : Region) (bound : ∀ hi, (readLimbs c.cpu.mem (lane r hi).base).value < modulus) :
      ofLE (coefficients c.cpu r).c0 < modulus ∧ ofLE (coefficients c.cpu r).c1 < modulus := by
    exact ⟨by rw [coefficients, Crypto.BlsFpNeg.ofLE_words]; exact bound false,
      by rw [coefficients, Crypto.BlsFpNeg.ofLE_words]; exact bound true⟩
  obtain ⟨a0,a1⟩ := canonical _ c.leftCanonical
  obtain ⟨b0,b1⟩ := canonical _ c.rightCanonical
  have equation (hi : Bool) :
      (readLimbs out.mem (lane (destination c.cpu) hi).base).value =
        Crypto.BlsFpAdd.ethlibReference (readLimbs c.cpu.mem (lane (left c.cpu) hi).base).bytes
          (readLimbs c.cpu.mem (lane (right c.cpu) hi).base).bytes := by
    rw [words hi]
    exact Crypto.BlsFpAdd.residues_ethlib _ _ (c.leftCanonical hi) (c.rightCanonical hi)
  have value : coefficientValues out (destination c.cpu) =
      ethlibReference (coefficients c.cpu (left c.cpu)) (coefficients c.cpu (right c.cpu)) := by
    unfold coefficientValues
    rw [ethlib_agreement _ _ a0 a1 b0 b1]
    exact Prod.ext ((equation false).trans (Crypto.BlsFpAdd.ethlib_agreement _ _ a0 b0))
      ((equation true).trans (Crypto.BlsFpAdd.ethlib_agreement _ _ a1 b1))
  simp only [coefficientValues, coefficients, laneLow, laneHigh] at value
  exact value

theorem embed_add {origin entry s t : CPU} {events : List (List Access)}
    (pc : entry.pc = addAt origin.pc) (path : BlsFp2AddStandard.RISCV64.Path entry s events t) :
    Trail origin s events t := by
  have addr (i : BlsFp2AddStandard.RISCV64.ImageId) : i.addr entry = (Image.add i).address origin := by
    cases i <;> simp only [BlsFp2AddStandard.RISCV64.ImageId.addr,pc] <;> rfl
  induction path with
  | nil => exact .wrapper (.nil _)
  | segment i step _ ih =>
    rw [addr] at step
    exact .append (.segment (.add i) i.verified step) ih

theorem add_step (c : Invocation base) (h : AddReady base c.cpu s) :
    let e := entered .denom base s
    Path c.cpu e (trace e) (native e) ∧
      Wrote base c.cpu s (native e) .denom 3 (addResult c.cpu s) := by
  let e := entered .denom base s
  let child := addResources c h
  have a := entered_effect .denom base s
  have pc : e.pc = addAt c.cpu.pc := by rw [c.pc]; exact a.pc
  have ok := serial_result child
  have path := (embed_add (entry := e) pc (native_path child)).withFixed (ok.registers 3 (by decide)) (ok.registers 4 (by decide))
  have g : AddGeometry c.cpu e := add_geometry h
  have exit : ChildExit e (native e) :=
    ⟨ok.pc, ok.registers 2 (by decide), ok.registers 9 (by decide), ok.registers 18 (by decide),
      ok.registers 19 (by decide)⟩
  refine ⟨path,LocalState.write c h.toLocalState exit path ?_ ?_⟩
  · have arithmetic := add_value child
    change (readFp2 (native e).mem (destination e).base).values =
      ethlibReference (readFp2 e.mem (left e).base).bytes (readFp2 e.mem (right e).base).bytes at arithmetic
    have mem : e.mem = s.mem := a.memory
    rw [g.dst,g.a,g.b,mem] at arithmetic
    exact arithmetic.trans (add_result _ _ h.lhs h.rhs)
  · intro p off away
    apply ok.unchanged
    rintro (spill | dest)
    · apply off
      apply child_inside c 32 (by decide)
      rw [← g.scratch]; exact spill
    · apply away
      rw [← g.dst]; exact dest

theorem paired_add (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : AddReady base a.cpu s) (hb : AddReady base b.cpu t) :
    ∃ events outA outB, events.length ≤ 6 + stepCount ∧
      Path a.cpu s events outA ∧ Path b.cpu t events outB ∧
      Wrote base a.cpu s outA .denom 3 (addResult a.cpu s) ∧
      Wrote base b.cpu t outB .denom 3 (addResult b.cpu t) := by
  obtain ⟨front,len,leftRun,rightRun⟩ := invoke_path a b .denom ha.toLocalState hb.toLocalState
  obtain ⟨pa,sa⟩ := add_step a ha
  obtain ⟨pb,sb⟩ := add_step b hb
  have ga := add_geometry ha
  have gb := add_geometry hb
  have eq := public_trace (addResources a ha) (addResources b hb)
    ⟨rfl, entered_stack (site := .denom) same ha.cursor hb.cursor,
      (entered_effect .denom base s).link.trans (entered_effect .denom base t).link.symm,
      (congrArg Region.base ga.a).trans ((operand_same same (.work 2)).trans (congrArg Region.base gb.a).symm),
      (congrArg Region.base ga.b).trans ((operand_same same (.work 1)).trans (congrArg Region.base gb.b).symm),
      (congrArg Region.base ga.dst).trans ((operand_same same (.work 3)).trans (congrArg Region.base gb.dst).symm)⟩
  change trace (entered .denom base s) = trace (entered .denom base t) at eq
  rw [← eq] at pb
  refine ⟨_,_,_,?_,leftRun.append pa,rightRun.append pb,sa,sb⟩
  rw [List.length_append,trace_size]
  exact Nat.add_le_add_right len _

#print axioms add_value
#print axioms embed_add
#print axioms add_step
#print axioms paired_add

end Crypto.BlsSimpleSwu.RISCV64
