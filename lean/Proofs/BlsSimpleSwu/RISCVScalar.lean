import Proofs.BlsSimpleSwu.RISCVScalarAdmission
import Proofs.BlsFp2Mul.ScalarMemory
import Proofs.BlsFp2Add.ARMEqual

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFpNeg (Words ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.BlsFpAdd (addResidues residues_reference)
open Crypto.BlsFpAdd.RISCV64 (checked_image sail_image serial call_grants public_trace)
open Crypto.BlsFp2Mul (fieldRegion coefficient_write_outside read_field_written)
open Crypto.BlsFp2Add.ARM64 (high_outside original_words)
open Crypto.BlsFp6Neg (readFp2 fp2Region)
open Crypto.AES128CTR.RISCV64 (observations observations_length runDecoded run_keeps_register)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.HMACSHA256.RISCV64 (aligned_link)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography.Bls (Fp)

variable {base : Addr} {s t : CPU}

private theorem store_pair (m : Arm64.Memory) (p : Addr) (w : Words)
    (valid : (fp2Region p).Valid) :
    (readFp2 (writeWords m p w) p).values = (w.value,(readFp2 m p).values.2) := by
  have unchanged := original_words m p (p + 48#64) w (high_outside p p valid valid (.inl rfl))
  simp only [readFp2, BlsFp2Add.Coefficients.values, read_field_written, unchanged]

private theorem low_field (p : Addr) :
    fieldRegion p = HMACSHA256.regionSlice (fp2Region p) 0 48 := by
  simp [fieldRegion, HMACSHA256.regionSlice, fp2Region]

def scalarResult (origin current : CPU) :=
  increment (read (layout origin) current.mem (.work 7))

theorem scalar_step (c : Invocation base) (p : ScalarReady base c.cpu s) :
    let e := entered .plusOne base s
    let out := runDecoded BlsFpAdd.RISCV64.code e
    Path c.cpu e (observations BlsFpAdd.RISCV64.code e) out ∧
      Wrote base c.cpu s out .plusOne 7 (scalarResult c.cpu s) := by
  let e := entered .plusOne base s
  let out := runDecoded BlsFpAdd.RISCV64.code e
  have ctx : Context c.cpu e := entered_context (c := c) .plusOne p.context
  have edge := entered_effect .plusOne base s
  have a : ScalarArgs c.cpu e := scalar_args c p
  obtain ⟨grants,modulus,left,right⟩ := scalar_operands c p
  obtain ⟨stored,ret,stack⟩ := serial e modulus left right
  have link : (e.reg 1#5).toNat % 2 = 0 := by
    rw [show e.reg 1#5 = _ from edge.link]; exact aligned_return c _
  have exit : ChildExit e out := by
    refine ⟨ret.trans (aligned_link _ link), stack, ?_, ?_, ?_⟩ <;>
      apply run_keeps_register <;> decide +kernel
  have grant : CodeGrants BlsFpAdd.riscvInstructions (scalarAt c.cpu.pc) e := by
    refine ⟨c.alignedCode .scalar, (allPerm_true_iff _ _ _ _).mpr ?_⟩
    intro i h
    exact (allPerm_true_iff _ _ _ _).mp (ctx.placed (c := c) .scalar).executable i
      (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
  have pc : e.pc = scalarAt c.cpu.pc + BitVec.ofNat 64 0 := by simpa using a.pc
  have part : Trail c.cpu e (observations BlsFpAdd.RISCV64.code e) out :=
    .segment .scalar BlsFpAdd.RISCV64.sail_image (Crypto.P256.ModAdd.RISCV64.Linked.fragment_replay BlsFpAdd.RISCV64.checked_image pc (ctx.encoded (c := c) .scalar)
      grant (call_grants grants))
  have path := part.withFixed (by apply run_keeps_register; decide +kernel)
    (by apply run_keeps_register; decide +kernel)
  let dst := (Operand.work 7).addr (layout c.cpu)
  have valid : (fp2Region dst).Valid := Operand.valid (layout_valid c.toResources) (.work 7)
  let w := addResidues (readWords e.mem (e.reg 11#5)) (readWords e.mem (e.reg 12#5))
  have value : w.value = ((readFp2 s.mem dst).values.1 + fromFp Fp.one) % BlsFpNeg.modulus := by
    have val := residues_reference _ _ left right
    simp only [BlsFpAdd.reference, ofLE_words] at val
    refine val.trans ?_
    change ((readWords e.mem (e.reg 11#5)).value +
      (BlsFpSub.RISCV64.readLimbs e.mem (e.reg 12#5)).value) % BlsFpNeg.modulus = _
    rw [a.src, a.one, one_value c ctx, show e.mem = s.mem from edge.memory]
    rfl
  have result : out.mem = writeWords e.mem dst w := by
    change out.mem = writeWords e.mem (e.reg 10#5) w at stored
    rw [stored, a.dst]
  refine ⟨path,LocalState.write c p.toLocalState exit path ?_ ?_⟩
  · change (readFp2 out.mem dst).values = _
    rw [result, store_pair _ _ _ valid, value, show e.mem = s.mem from edge.memory]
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
    ∃ ev sa sb, ev.length ≤ 6 + BlsFpAdd.RISCV64.code.length ∧
      Path a.cpu s ev sa ∧ Path b.cpu t ev sb ∧
      Wrote base a.cpu s sa .plusOne 7 (scalarResult a.cpu s) ∧
      Wrote base b.cpu t sb .plusOne 7 (scalarResult b.cpu t) := by
  obtain ⟨front,len,left,right⟩ := invoke_path a b .plusOne ha.toLocalState hb.toLocalState
  obtain ⟨pa,wa⟩ := scalar_step a ha
  obtain ⟨pb,wb⟩ := scalar_step b hb
  have x := scalar_args a ha
  have y := scalar_args b hb
  have dst := operand_same same (.work 7)
  have one : (literalArea a.cpu .one).base = (literalArea b.cpu .one).base :=
    congrArg (· + BitVec.ofNat 64 riscvOneDelta) same.pc
  have link := (entered_effect .plusOne base s).link.trans (entered_effect .plusOne base t).link.symm
  have agree := public_trace (s := entered .plusOne base s) (t := entered .plusOne base t)
    ⟨x.pc.trans ((congrArg scalarAt same.pc).trans y.pc.symm), x.src.trans (dst.trans y.src.symm),
      x.one.trans (one.trans y.one.symm),x.dst.trans (dst.trans y.dst.symm),link,
      entered_stack (site := .plusOne) same ha.cursor hb.cursor⟩
  rw [← agree] at pb
  refine ⟨_,_,_,?_,left.append pa,right.append pb,wa,wb⟩
  rw [List.length_append, observations_length]
  exact Nat.add_le_add_right len _

#print axioms scalar_step
#print axioms paired_scalar

end Crypto.BlsSimpleSwu.RISCV64
