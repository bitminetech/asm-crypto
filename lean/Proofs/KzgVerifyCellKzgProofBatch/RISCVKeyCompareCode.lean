import Proofs.KzgVerifyCellKzgProofBatch.RISCVChain
import Proofs.KzgVerifyCellKzgProofBatch.RISCVKeyCompare

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 52000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path)
open Crypto.AES128CTR.RISCV64 (Op observations DataGrants runDecoded)
open Crypto.RISCV64 (CPU)

inductive Piece where
  | start | word | finish

def offset : Piece → Nat
  | .start => 270
  | .word => 278
  | .finish => 304

def code : Piece → List Op
  | .start => compareStart
  | .word => compareWord
  | .finish => compareEnd

theorem linked (p : Piece) : Placed.checkFragment .verify (offset p) (code p) = true := by
  cases p <;> decide +kernel

theorem replay {c : Context} (p : Piece) (s : CPU)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset p))
    (image : Installed c s) (grants : DataGrants (code p) s) :
    Path c s (observations (code p) s) (runDecoded (code p) s) :=
  Placed.fragment_replay (off := offset p) (ops := code p)
    (linked p) pc image.1 image.2 grants

#print axioms linked
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search
