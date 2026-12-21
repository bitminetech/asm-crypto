import Proofs.KzgRecoverCellsAndKzgProofs.RISCVProductCopyLoop

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.PointLoop

open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants observations)
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.BlsXmd.RISCV64 (br)
open Blocks (Context Installed Path lower)
open Crypto.BlsXmd.RISCV64 (ins li add lift)

open Pointwise (Stage)
open Crypto.BlsXmd.RISCV64 (mov)

inductive Block where
  | init | prepare | next

def offset (p : Stage) : Block → Nat
  | .init => match p with | .times => 788 | .quotient => 986
  | .prepare => match p with | .times => 818 | .quotient => 1016
  | .next => match p with | .times => 858 | .quotient => 1056

def code (_p : Stage) : Block → List Op
  | .init => [li 27 0]
  | .prepare => [ins (.slli 6 27 5),ins (.add 6 6 26) 2,lift (.lui 7 1581056),add 7 7 1088,
    ins (.add 7 7 20) 2,mov 29 7,mov 30 6,li 7 4]
  | .next => [add 27 27 1 2,li 5 8192,br .ltu 27 5 (-72)]

def checked (p : Stage) (k : Block) :=
  Placed.checkFragment .recover (offset p k) ((code p k).map lower)

theorem linked (p : Stage) (k : Block) : checked p k = true := by
  cases p <;> cases k
  all_goals decide +kernel

def Grants (_c : Context) (p : Stage) (b : Block) (s : CPU) :=
  Crypto.AES128CTR.RISCV64.DataGrants ((code p b).map lower) s

theorem replay {c : Context} (p : Stage) (b : Block) (s : CPU)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset p b))
    (image : Installed c s) (grants : Grants c p b s) :
    Path c s (observations (code p b) s) (execute (code p b) s) := by
  have path := Placed.fragment_replay (off := offset p b) (ops := (code p b).map lower)
    (linked p b) pc image.1 image.2 grants
  rwa [Blocks.log,Crypto.AES128CTR.RISCV64.run_core] at path

#print axioms linked
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.PointLoop
