import Proofs.BlsG2Uncompress.RISCVArithmeticWalk
import Proofs.BlsG2Uncompress.RISCVThroughSign

set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun CheckedSailImage)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc restricted_read8 restricted_scope restore_replay)
open Crypto.BlsFpSqrt.RISCV64.Standard (restore_poly restore_power)
open Crypto.BlsFpInverse.RISCV64.Standard (restore_enclosing EnclosingSail native_borrowed_enclosing widen_placement)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell)

variable {sc : BorrowScope} {bytes : List (Array UInt8)}


private def packedChunk (c : Array UInt8) : Bool :=
  c.size == if ((c[1]!.toBitVec).append (c[0]!.toBitVec)).setWidth 2 = 3#2 then 4 else 2

private theorem poly_image (h : PolyCertificate bytes) (packed : bytes.all packedChunk = true) :
    PolyImage bytes := ⟨h, fun c hit => beq_iff_eq.mp (List.all_eq_true.mp packed c hit)⟩

open Crypto.BlsFpFromBytes.StandardRISCV64 (Image wrapper_valid sail_certificate)

theorem parser_image (i : Image) : PolyImage i.bytes := by
  cases i with
  | parser => exact poly_image ⟨wrapper_valid, sail_certificate⟩ (by decide +kernel)
  | multiply =>
    exact poly_image ⟨Crypto.BlsFpMul.RISCV64.StandardCall.operand_forms,
      Crypto.BlsFpMul.RISCV64.StandardCall.sail_certificate⟩ (by decide +kernel)

theorem ParserRun.walk (path : ParserRun (parserTarget base) a events b)
    (space : FiniteParserPlacement base s) (st : Stable s a) : Walk a events b := by
  have images (i : Image) : TextImage i.bytes (i.address (parserTarget base)) a :=
    TextImage.advance ⟨space.image i, space.executable i⟩ st
  cases path with
  | reject p => exact .poly (images .parser) (parser_image .parser) p
  | accept p q r =>
    have first := poly_stable p
    have last := first.trans (poly_stable q)
    exact .append (.append (.poly (images .parser) (parser_image .parser) p)
      (.poly ((images .multiply).advance first) (parser_image .multiply) q))
      (.poly ((images .parser).advance last) (parser_image .parser) r)

theorem sign_image (i : Crypto.BlsFp2SignBit.RISCV64.StandardCall.Image) : PolyImage i.bytes := by
  apply poly_image ⟨i.valid, i.certificate⟩
  cases i with
  | wrapper => decide +kernel
  | sign j =>
    cases j with
    | wrapper => decide +kernel
    | child k => cases k <;> decide +kernel

theorem sign_path_walk (run : Crypto.BlsFp2SignBit.RISCV64.StandardCall.LinkedRun (signPC base) a events b)
    (room : SignRoom base s) (st : Stable s a) : Walk a events b := by
  induction run with
  | done => exact .nil _
  | @segment a t u i ops front back path tail ih =>
    have code : TextImage i.bytes (i.address (signPC base)) (signEntry base s) :=
      ⟨room.images i, room.executable i⟩
    have current : Stable (signEntry base s) a := st.memory (entered_effect .sign base s).memory rfl
    exact .append (.poly (code.advance current) (sign_image i) path) (ih (st.trans (poly_stable path)))

#print axioms parser_image
#print axioms ParserRun.walk
#print axioms sign_image
#print axioms sign_path_walk

end Crypto.BlsG2Uncompress.RISCV64
