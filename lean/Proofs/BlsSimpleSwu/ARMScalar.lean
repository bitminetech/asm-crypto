import Proofs.BlsSimpleSwu.ARMScalarAdmission
import Proofs.BlsFp2Add.ARMEqual

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsFpNeg (Words ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.BlsFpAdd (addResidues residues_reference)
open Crypto.BlsFpAdd.ARM64 (Operands program execute serial public_trace)
open Crypto.BlsFp2Mul (fieldRegion coefficient_write_outside read_field_written)
open Crypto.BlsFp2Add.ARM64 (high_outside original_words)
open Crypto.BlsFp6Neg (readFp2 fp2Region)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.AES128CTR.ARM64 (nativeSaved decoded_register_frame)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography.Bls (Fp)

variable {base : Address} {s t : State}

private theorem scalar_decoded : checkStraightLine program 0 BlsFpAdd.ARM64.code = true := by decide +kernel

private theorem store_pair (m : Arm64.Memory) (p : Address) (w : Words)
    (valid : (fp2Region p).Valid) :
    (readFp2 (writeWords m p w) p).values = (w.value,(readFp2 m p).values.2) := by
  have unchanged := original_words m p (p + 48#64) w (high_outside p p valid valid (.inl rfl))
  simp only [readFp2, BlsFp2Add.Coefficients.values, read_field_written, unchanged]

private theorem low_field (p : Address) :
    fieldRegion p = HMACSHA256.regionSlice (fp2Region p) 0 48 := by
  simp [fieldRegion, HMACSHA256.regionSlice, fp2Region]

def scalarResult (base : Address) (origin current : State) :=
  increment (read (layout base origin) current.mem (.work 7))

theorem scalar_step (c : Invocation base) (p : ScalarReady base c.cpu s) :
    let e := entered .plusOne s
    let out := execute e
    ∃ ev, LinkedExecution (imageAt base) e ev out ∧ Replay (program (scalarAt base)) e BlsFpAdd.ARM64.code ev out ∧
      Wrote base c.cpu s out .plusOne 7 (scalarResult base c.cpu s) := by
  intro e out
  have ops := scalar_operands c p
  have a := scalar_args p
  have ctx := (LocalState.call (site := .plusOne) p.toLocalState).2
  have edge := entered_effect .plusOne base s p.cursor.pc
  obtain ⟨stored, ret, stack, live⟩ := serial e ops
  have running : out.status = .Running := live.trans (edge.live.trans p.cursor.live)
  have saved := decoded_register_frame nativeSaved BlsFpAdd.ARM64.code e (by decide +kernel)
  have exit : ChildExit .plusOne s out :=
    ⟨ret, stack, running, saved.regs 19 (by decide), saved.regs 20 (by decide), saved.regs 21 (by decide)⟩
  have entry : e.pc = scalarAt base + BitVec.ofNat 64 0 := by simpa using (show e.pc = scalarAt base from edge.pc)
  obtain ⟨ev,walk⟩ := fragment_replay scalar_decoded entry (ctx.loaded .scalar) running
  have path := replay_linked (imageAt := imageAt base) (routine := .scalar) walk
    (checkStraightLine_permitted scalar_decoded)
  let dst := (Operand.work 7).addr (layout base c.cpu)
  have valid := Operand.valid (layout_valid c) (.work 7)
  rw [Operand.area] at valid
  let w := addResidues (readWords e.mem (e.readReg64 .x1)) (readWords e.mem (e.readReg64 .x2))
  have value : w.value = ((readFp2 s.mem dst).values.1 + fromFp Fp.one) % BlsFpNeg.modulus := by
    have val := residues_reference _ _ ops.leftCanonical ops.rightCanonical
    simp only [BlsFpAdd.reference, ofLE_words] at val
    refine val.trans ?_
    rw [a.src, a.one, one_value c ctx, edge.memory]
    rfl
  have result : out.mem = writeWords e.mem dst w := by rw [stored, a.dst]
  refine ⟨ev,path,walk,LocalState.write c p.toLocalState exit path ?_ ?_⟩
  · change (readFp2 out.mem dst).values = _
    rw [result, store_pair _ _ _ valid, value, edge.memory]
    rfl
  · intro q _ away
    rw [result]
    apply coefficient_write_outside
    · rw [low_field]
      exact regionSlice_valid _ 0 48 valid (by change 48 ≤ 96; decide)
    · rw [low_field]
      exact fun h => away (regionSlice_inside _ 0 48 valid (by change 48 ≤ 96; decide) q h)

theorem paired_scalar (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : ScalarReady base a.cpu s) (hb : ScalarReady base b.cpu t) :
    ∃ sa sb ev, ev.length = 6 + BlsFpAdd.ARM64.code.length ∧
      LinkedExecution (imageAt base) s ev sa ∧ LinkedExecution (imageAt base) t ev sb ∧
      Wrote base a.cpu s sa .plusOne 7 (scalarResult base a.cpu s) ∧
      Wrote base b.cpu t sb .plusOne 7 (scalarResult base b.cpu t) := by
  obtain ⟨ea,pa,wa,ra⟩ := scalar_step a ha
  obtain ⟨eb,pb,wb,rb⟩ := scalar_step b hb
  have da := entered_effect .plusOne base s ha.cursor.pc
  have db := entered_effect .plusOne base t hb.cursor.pc
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 976#64) same.stack
  have pos := ha.cursor.stack.trans (work.trans hb.cursor.stack.symm)
  have equal : ea = eb := by
    apply public_trace wa wb
    refine ⟨da.pc.trans db.pc.symm, da.stack.trans (pos.trans db.stack.symm), ?_⟩
    intro r member
    simp [Crypto.Kzg.FrSub.ARM64.publicArgsFor] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact (scalar_args ha).dst.trans ((operand_same same (.work 7)).trans (scalar_args hb).dst.symm)
    · exact (scalar_args ha).src.trans ((operand_same same (.work 7)).trans (scalar_args hb).src.symm)
    · exact (scalar_args ha).one.trans (scalar_args hb).one.symm
    · exact da.link.trans db.link.symm
  have left := (LocalState.call (site := .plusOne) ha.toLocalState).1
  have right := (LocalState.call (site := .plusOne) hb.toLocalState).1
  rw [← work] at right
  rw [← equal] at pb
  refine ⟨_,_,_,?_,left.append pa,right.append pb,ra,rb⟩
  rw [List.length_append, invoke_events_length, wa.event_count]
  rfl

#print axioms scalar_step
#print axioms paired_scalar

end Crypto.BlsSimpleSwu.ARM64
