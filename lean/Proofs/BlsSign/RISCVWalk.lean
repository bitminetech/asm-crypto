import Proofs.BlsSign.RISCVSerial
import Proofs.BlsHashToG2Point.RISCVSchedule
import Proofs.BlsSecretKey.RISCVSail

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Address BorrowScope CallAccess)
open Crypto.BlsClearCofactor.RISCV64 (Included Permits Trace Ambient)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage linked_stable)
variable {s t u a b entry : CPU} {sc small : BorrowScope} {base top : Addr}
  {e f : Trace} {tick : Nat} {m n : Machine} {ctx : Ambient sc}

theorem wrapper_walk (run : Replay base s e t) (image : TextImage riscvInstructions base s) :
    Walk s e t := by
  refine .scalar (base := base) image wrapper_sail ?_
  clear image
  induction run with
  | nil => exact .nil _
  | @step a b op tail fetch grant _ ih => exact .step (op := op) fetch grant ih



open Crypto.BlsG2Uncompress.RISCV64 (PolyImage)
open Crypto.BlsSecretKey.RISCV64 (operand_forms sail_decode)

def ParserText (base : Addr) (s : CPU) :=
  TextImage BlsSecretKey.RISCV64.instructions (parserBase base) s

private def packedChunk (c : Array UInt8) : Bool :=
  c.size == if ((c[1]!.toBitVec).append (c[0]!.toBitVec)).setWidth 2 = 3#2 then 4 else 2

theorem parser_image : PolyImage BlsSecretKey.RISCV64.instructions := by
  have all : BlsSecretKey.RISCV64.instructions.all packedChunk = true := by decide +kernel
  exact ⟨⟨operand_forms,sail_decode⟩,fun c hit => beq_iff_eq.mp (List.all_eq_true.mp all c hit)⟩

theorem Choice.walk (path : Choice base s e t) (image : TextImage riscvInstructions base s)
    (secret : ParserText base s) : Walk s e t := by
  cases path with
  | run before branch =>
    cases before with
    | run front native =>
      have first := wrapper_walk front image
      have parser := Walk.poly (TextImage.advance secret first.stable) parser_image native
      have both := first.append parser
      exact both.append (wrapper_walk branch (image.advance both.stable))

theorem EncHop.walk (path : EncHop base s e t) (image : TextImage riscvInstructions base s) :
    Walk s e t := by
  cases path with
  | run front enc => exact (wrapper_walk front image).append enc.path.walk

#print axioms wrapper_walk
#print axioms parser_image
#print axioms Choice.walk
#print axioms EncHop.walk

end Crypto.BlsSign.RISCV64.Stages
