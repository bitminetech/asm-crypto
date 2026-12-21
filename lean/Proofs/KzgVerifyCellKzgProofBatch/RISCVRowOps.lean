import Proofs.KzgVerifyCellKzgProofBatch.RISCVRowControl

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path lower)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins li br mov add)

def args : Rows → List Op
  | .commitments =>
    [li 5 48 4,.mul false 26 25 5,ins (.add 26 26 18) 2,
     ins (.load .double 6 2 88) 2,li 5 144 4,.mul false 11 6 5,
     ins (.load .double 5 2 16) 2,ins (.add 11 11 5) 2,mov 10 26]
  | .cells =>
    [ins (.slli 6 25 11),ins (.load .double 12 2 32) 2,ins (.add 12 12 6) 2,
     ins (.add 10 20 6),ins (.auipc 11 0),add 11 11 1030]
  | .proofs =>
    [li 5 48 4,.mul false 10 25 5,ins (.add 10 10 21) 2,li 5 144 4,
     .mul false 11 25 5,ins (.load .double 5 2 24) 2,ins (.add 11 11 5) 2]

def reset := [li 25 0]
def resultTest (r : Rows) := [br .ne 10 0
  (match r with | .commitments => 1128 | .cells => 954 | .proofs => 956)]

def call : Rows → CellRoutine.Call
  | .commitments => ⟨242,"crypto_kzg_validate_g1",-8112⟩
  | .cells => ⟨378,"crypto_kzg_blob_to_poly",-9008⟩
  | .proofs => ⟨418,"crypto_kzg_validate_g1",-8112⟩

def bodyStart : Rows → Nat
  | .commitments => 216
  | .cells => 358
  | .proofs => 396

inductive Block where
  | test | back | args | resultTest

def offset (r : Rows) : Block → Nat
  | .test => (site r).start
  | .back => (site r).increment
  | .args => bodyStart r
  | .resultTest => (call r).1 + 4

def code (r : Rows) : Block → List Op
  | .test => test r
  | .back => back r
  | .args => args r
  | .resultTest => resultTest r

def checked (r : Rows) (b : Block) :=
  Placed.checkFragment .verify (offset r b) ((code r b).map lower)

theorem linked (r : Rows) (b : Block) : checked r b = true := by
  cases r <;> cases b <;> decide +kernel

theorem member (r : Rows) : call r ∈ Calls.calls .verify := by
  cases r <;> decide +kernel

def Grants (_c : Context) (r : Rows) (b : Block) (s : CPU) :=
  Crypto.AES128CTR.RISCV64.DataGrants ((code r b).map lower) s

theorem replay {c : Context} (r : Rows) (b : Block) (s : CPU)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset r b))
    (image : Installed c s) (grants : Grants c r b s) :
    Path c s (observations (code r b) s) (execute (code r b) s) := by
  have path := Placed.fragment_replay (off := offset r b) (ops := (code r b).map lower)
    (linked r b) pc image.1 image.2 grants
  rwa [Blocks.log,Crypto.AES128CTR.RISCV64.run_core] at path

#print axioms linked
#print axioms member
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows
