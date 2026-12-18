import Proofs.BlsAggregate.RISCVImage
import Proofs.BlsAggregate.Agreement
import Proofs.BlsG2Uncompress.RISCVWalk
import Proofs.BlsG2Add.RISCVPlatform
import Proofs.BlsG2Uncompress.RISCVSerialPair

set_option maxRecDepth 26000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.Baseline (BorrowScope Region CallAccess)
open Crypto.RISCV64 (CPU Addr Access Memory MemorySchedule BorrowAgreement memoryEvent)
open Crypto.BlsG2Uncompress.RISCV64 (Walk Stable TextImage)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc restricted_read8 restricted_read64 restricted_scope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)

open Crypto.BlsAggregate.Image (riscvInstructions)
open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.ARM64.Imported (allPerm_true_iff)

variable {o b s t u : CPU} {i off : Nat} {p q : G2} {k : BLSSignature} {tail : Signatures}
  {e f : List (List Access)} {base : Addr}

open Crypto.RISCV64 (Reg)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fetch Loaded decoded_bytes fetch_instruction CheckedSailImage)
open Crypto.BlsG2Uncompress.RISCV64 (Fixed)

structure Run (s : CPU) (e : List (List Access)) (t : CPU) : Prop where
  walk : Walk s e t
  fixed : Fixed s t

theorem Run.append (p : Run s e t) (q : Run t f u) : Run s (e ++ f) u :=
  ⟨p.walk.append q.walk,p.fixed.trans q.fixed⟩

theorem Run.stable (p : Run s e t) : Stable s t := p.walk.stable

private def platformByte (bytes : Array UInt8) : Bool :=
  (decodeChunk bytes).any (fun op => decide (op.registerTarget ≠ some 3#5 ∧ op.registerTarget ≠ some 4#5))


private theorem wrapper_platform : riscvInstructions.all platformByte = true := by decide +kernel

private theorem fetch_target {op : Op} (img : TextImage riscvInstructions base s)
    (seen : fetch riscvInstructions base s = some op)
    (r : Reg) (h : r = 3#5 ∨ r = 4#5) : op.registerTarget ≠ some r := by
  obtain ⟨item⟩ := decoded_bytes (fetch_instruction img.loaded seen)
  have member : item.bytes ∈ riscvInstructions :=
    (congrArg (fun ls => item.bytes ∈ ls) item.partition).mpr (List.mem_append_right _ List.mem_cons_self)
  have safe := List.all_eq_true.mp wrapper_platform _ member
  unfold platformByte at safe
  rw [item.decoded] at safe
  have both : op.registerTarget ≠ some 3#5 ∧ op.registerTarget ≠ some 4#5 := of_decide_eq_true safe
  rcases h with rfl | rfl
  · exact both.1
  · exact both.2


theorem Run.scalar (img : TextImage riscvInstructions base s) (verified : CheckedSailImage riscvInstructions)
    (path : Replay riscvInstructions base s e t) : Run s e t := by
  refine ⟨.scalar img verified path,?_⟩
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  induction path with
  | nil => rfl
  | @step cur _ op _ fetched granted _ ih =>
    have one : Walk cur [op.accesses cur] (op.step cur) :=
      .scalar img verified (.step fetched granted (.nil _))
    exact (ih (img.advance one.stable)).trans (op.keeps_register cur r (fetch_target img fetched r h))

#print axioms Run.append
#print axioms Run.stable
#print axioms Run.scalar

end Crypto.BlsAggregate.RISCV64
