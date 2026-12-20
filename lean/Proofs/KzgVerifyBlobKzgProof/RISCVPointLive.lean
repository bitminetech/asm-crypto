import Proofs.KzgVerifyKzgProof.RISCVPointPatch
import Proofs.KzgVerifyBlobKzgProof.RISCVPointSite

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point

export Crypto.Kzg.VerifyKzgProof.RISCV64.Point (row row_event resumed retained)

open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.KzgValidateG1.RISCV64
open Crypto.BlsKeyValidatePoint.RISCV64 (restrictSchedule)
open Crypto.BlsKeyValidate.RISCV64 (shifted rejoin_run)
open Crypto.BlsCoreVerify.RISCV64.Stages (key_perm key_tracked key_reads keyAfter key_inside key_outside Log Allowed)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Included Live)
open Crypto.BlsG2Decode.RISCV64 (nested)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Frobenius.RISCV64 (Observation)
open Crypto.ARM64.Imported (CellsOnRange canRead_cells_eq)

variable {P Q : Addr → Prop} {env : MemorySchedule P} {tick offset : Nat} {m n : Machine}
  {s t a b : CPU} {es : List Event} {sc small : BorrowScope} {ctx : Ambient sc}

open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.BlsKeyValidatePoint.RISCV64 (callerInput callerOutput)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes SamePublic)
variable {base : Addr} {x y : CPU}

theorem reg (z : BorrowAgreement sc.protected s a) (j : Crypto.RISCV64.Reg) : a.reg j = s.reg j := by
  simp only [CPU.reg,z.registers]

theorem input (z : BorrowAgreement sc.protected s a) : callerInput a = callerInput s := by
  rw [callerInput,callerInput,reg z]

theorem dest (z : BorrowAgreement sc.protected s a) : output a = output s := by
  simp only [output,callerOutput,reg z]

theorem stack (z : BorrowAgreement sc.protected s a) : fullStack a = fullStack s := by
  simp only [fullStack,reg z]

theorem resources (r : Resources base s) (z : BorrowAgreement sc.protected s a) (g : PointSite base a) :
    Resources base a := by
  exact {
    room := by rw [reg z];exact r.room
    stackAlign := g.stackAlign
    inputAlign := by rw [input z];exact r.inputAlign
    outputAlign := by rw [dest z];exact r.outputAlign
    inputValid := by rw [input z];exact r.inputValid
    outputValid := by rw [dest z];exact r.outputValid
    stackOutput := by rw [stack z,dest z];exact r.stackOutput
    literalValid := g.literalValid
    literal := g.literal
    readLiteral := g.readLiteral
    readInput := g.readInput
    readStack := g.readStack
    writeStack := g.writeStack
    writeOutput := g.writeOutput
    wrapper := g.wrapper
    wrapperSuffix := g.wrapperSuffix
    placement := g.placement
    aligned := g.aligned
    point := g.point
    pointSuffix := g.pointSuffix
    pointPlace := g.pointPlace
    parser := g.parser
    subgroup := g.subgroup
    separated := g.separated
    ram := g.ram
    link := g.link
  }

theorem bytes (r : Resources base a) (z : BorrowAgreement sc.protected s a)
    (inc : Included (scopeAt base a) sc) : callerBytes a = callerBytes s := by
  apply Vector.ext
  intro j hj
  simp only [callerBytes,BlsG1Uncompress.ARM64.readMemoryBytes,Vector.getElem_ofFn]
  rw [← reg z]
  exact congrArg UInt8.ofBitVec (read8_of_cell _ (z.memory _ (inc.protectedAt _
    (.inl (.inr (.inr (.inr (.inr (caller_region_contains_offset _ r.inputValid j hj)))))))).symm)

theorem shared (r : Resources base x) (q : Resources base y)
    (z : BorrowAgreement sc.protected s x) (w : BorrowAgreement sc.protected t y)
    (i : Included (scopeAt base x) sc) (k : Included (scopeAt base y) sc) (h : SamePublic s t) :
    SamePublic x y :=
  ⟨(reg z _).trans (h.stack.trans (reg w _).symm),(reg z _).trans (h.input.trans (reg w _).symm),
    (reg z _).trans (h.output.trans (reg w _).symm),(reg z _).trans (h.link.trans (reg w _).symm),
    (bytes r z i).trans (h.bytes.trans (bytes q w k).symm)⟩

theorem result (r : Resources base a) (z : BorrowAgreement sc.protected s a)
    (inc : Included (scopeAt base a) sc) (h : Result base a b) :
    Result base s (keyAfter (scopeAt base a) s b) := by
  have raw := bytes r z inc
  refine ⟨h.pc.trans (reg z _),h.stack.trans (reg z _),fun slot mem => (h.saved slot mem).trans (reg z _),
    h.gp.trans (reg z _),h.tp.trans (reg z _),h.status.trans (congrArg Crypto.KzgValidateG1.RISCV64.status raw),?_,?_⟩
  · intro value decoded
    rw [← raw] at decoded
    rw [← reg z 11#5]
    exact (readPoint_eq (m := (keyAfter (scopeAt base a) s b).mem) (n := b.mem) r
      (fun p hit => key_inside (small := scopeAt base a) s b p (.inr hit))).trans (h.point value decoded)
  · intro p _ st out
    by_cases hit : (scopeAt base a).exclusive p
    · rw [key_inside s b p hit]
      rw [← stack z] at st
      rw [← dest z,← raw] at out
      exact (h.frame p (.inr hit) st out).trans (z.memory p (inc.protectedAt _ (.inr hit))).symm
    · exact key_outside s b p hit

#print axioms reg
#print axioms input
#print axioms dest
#print axioms stack
#print axioms resources
#print axioms bytes
#print axioms shared
#print axioms result

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point
