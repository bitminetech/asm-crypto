import Proofs.KzgVerifyImpl.RISCVSerial
import Proofs.KzgFrCanonical.RISCVSchedule
import Proofs.KzgFrMul.RISCVSail
import Proofs.BlsG2Uncompress.RISCVArithmeticWalk
import Proofs.BlsHashToG2Point.RISCVSchedule

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : CPU}


open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage PolyImage linked_stable neg_path_walk)
open Crypto.Poly1305.RISCV64 (decodeChunk)
open Crypto.BlsClearCofactor.RISCV64 (Trace)
open LeanRV64D
variable {e : Trace}

theorem wrapper_sail : CheckedSailImage riscvInstructions :=
  ⟨by decide +kernel,fun m profile i hi => decoded_official m profile i hi⟩

theorem wrapper_walk (run : Replay base s e t) (image : TextImage riscvInstructions base s) :
    Walk s e t := by
  refine .scalar (base := base) image wrapper_sail ?_
  clear image
  induction run with
  | nil => exact .nil _
  | @step a b op tail fetch grant _ ih => exact .step (op := op) fetch grant ih

private def packedChunk (c : Array UInt8) : Bool :=
  c.size == if ((c[1]!.toBitVec).append (c[0]!.toBitVec)).setWidth 2 = 3#2 then 4 else 2


theorem negate_image : PolyImage Crypto.KzgFrNeg.riscvInstructions := by
  have all : Crypto.KzgFrNeg.riscvInstructions.all packedChunk = true := by decide +kernel
  refine ⟨⟨by decide +kernel,?_⟩,fun c hit => beq_iff_eq.mp (List.all_eq_true.mp all c hit)⟩
  intro m i profile inside
  have complete : checkedKzgFrNegStarts = List.range Crypto.KzgFrNeg.riscvInstructions.length := by decide +kernel
  exact kzgfrnegDecodeAtStarts m profile i (by rw [complete];exact List.mem_range.mpr inside)

theorem negate_walk (p : NegSite (negBase base) s) (r : NegPath base s e t) : Walk s e t := by
  exact .poly ⟨p.code,p.executable⟩ negate_image r

theorem canon_image : PolyImage Crypto.Kzg.FrCanonical.riscvInstructions := by
  have all : Crypto.Kzg.FrCanonical.riscvInstructions.all packedChunk = true := by decide +kernel
  exact ⟨⟨Crypto.Kzg.FrCanonical.RISCV64.wrapper_valid,Crypto.Kzg.FrCanonical.RISCV64.wrapper_certificate⟩,
    fun c hit => beq_iff_eq.mp (List.all_eq_true.mp all c hit)⟩

theorem multiply_image : PolyImage Crypto.Kzg.FrMul.riscvInstructions := by
  have all : Crypto.Kzg.FrMul.riscvInstructions.all packedChunk = true := by decide +kernel
  exact ⟨⟨Crypto.Kzg.FrMul.RISCV64.operand_forms,Crypto.Kzg.FrMul.RISCV64.sail_certificate⟩,
    fun c hit => beq_iff_eq.mp (List.all_eq_true.mp all c hit)⟩

theorem canon_walk (v : Crypto.Kzg.FrCanonical.RISCV64.Invocation base)
    (r : Crypto.Kzg.G1Fft.RISCV64.Session.Canonical.Route v e t) : Walk v.cpu e t := by
  obtain ⟨_,_,_,p,rfl,rfl⟩ := r
  have w : TextImage Crypto.Kzg.FrCanonical.riscvInstructions base v.cpu :=
    ⟨v.image .canonical,v.executable .canonical⟩
  have c : TextImage Crypto.Kzg.FrMul.riscvInstructions (Crypto.Kzg.FrCanonical.RISCV64.multiplyBase base) v.cpu :=
    ⟨v.image .multiply,v.executable .multiply⟩
  have start := Walk.poly w canon_image p.wrapper
  have first := start.append (.poly (c.advance start.stable) multiply_image p.inner)
  exact first.append (.poly (w.advance first.stable) canon_image p.tail)

theorem flip_walk (p : Crypto.BlsFp2NegStandard.RISCV64.Placed s s)
    (r : Crypto.BlsFp2NegStandard.RISCV64.Path s s e t) : Walk s e t :=
  neg_path_walk r (fun i => ⟨p.image i,p.exec i⟩)

theorem addP_walk (r : Crypto.BlsG1Add.Standard.RISCV64.Path a s e t)
    (images : ∀ i : Crypto.BlsG1Add.Standard.RISCV64.Image, TextImage i.bytes (i.addr a) s) : Walk s e t := by
  induction r with
  | nil => exact .nil _
  | segment i head _ ih =>
    exact .append (.scalar (images i) i.verified head)
      (ih (fun j => (images j).advance (linked_stable head)))

theorem addQ_walk (r : Crypto.BlsG2Add.RISCV64.Path a s e t)
    (images : ∀ i : Crypto.BlsG2Add.RISCV64.Image, TextImage i.bytes (i.addr a) s) : Walk s e t := by
  induction r with
  | nil => exact .nil _
  | segment i head _ ih =>
    exact .append (.scalar (images i) i.verified head)
      (ih (fun j => (images j).advance (linked_stable head)))

#print axioms wrapper_sail
#print axioms wrapper_walk
#print axioms negate_image
#print axioms negate_walk
#print axioms canon_image
#print axioms multiply_image
#print axioms canon_walk
#print axioms flip_walk
#print axioms addP_walk
#print axioms addQ_walk

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
