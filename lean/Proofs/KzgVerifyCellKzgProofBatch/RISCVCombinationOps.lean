import Proofs.KzgVerifyCellKzgProofBatch.RISCVProofInputs

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Combination

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path lower)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins li br mov add)

open Crypto.BlsXmd.RISCV64 (lift)

def offset : Linear → Nat
  | .proofs => 604
  | .commitments => 728
  | .interpolant => 988
  | .scaled => 1106

def call : Linear → CellRoutine.Call
  | .proofs => ⟨644,"crypto_kzg_g1_lincomb",-7344⟩
  | .commitments => ⟨752,"crypto_kzg_g1_lincomb",-7344⟩
  | .interpolant => ⟨1024,"crypto_kzg_g1_lincomb",-7344⟩
  | .scaled => ⟨1130,"crypto_kzg_g1_lincomb",-7344⟩

def initial : List Op := [ins (.load .double 18 2 80) 2,ins (.store .double 24 2 80) 2,
  ins (.slli 20 24 5),li 5 40960,add 5 5 (-1752),ins (.add 20 20 5) 2]

def gap (b : Linear) := BitVec.ofNat 64 b.result - 270336#64

def fetch (b : Linear) : List Op := [lift (.lui 5 270336),add 5 5 (gap b),ins (.add 14 22 5)] ++
  (match b with
  | .interpolant => [lift (.lui 5 589824),ins (.add 10 9 5),mov 11 26,
      ins (.auipc 12 0),add 12 12 390]
  | .commitments => [ins (.load .double 10 2 16) 2,ins (.load .double 11 2 48) 2,add 12 2 88 2]
  | .proofs => [ins (.load .double 10 2 24) 2,ins (.load .double 11 2 40) 2,add 12 2 80 2]
  | .scaled => [ins (.load .double 10 2 24) 2,ins (.load .double 11 2 64) 2,add 12 2 80 2]) ++
  [mov 13 18,ins (.store .double 20 13 0)]

def code (b : Linear) := (match b with | .proofs => initial | _ => []) ++ fetch b

def checked (b : Linear) :=
  Placed.checkFragment .verify (offset b) ((code b).map lower)

theorem linked (b : Linear) : checked b = true := by
  cases b <;> decide +kernel

theorem member (b : Linear) : call b ∈ Calls.calls .verify := by
  cases b <;> decide +kernel

def Grants (_c : Context) (b : Linear) (s : CPU) :=
  Crypto.AES128CTR.RISCV64.DataGrants ((code b).map lower) s

theorem replay {c : Context} (b : Linear) (s : CPU)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (observations (code b) s) (execute (code b) s) := by
  have path := Placed.fragment_replay (off := offset b) (ops := (code b).map lower)
    (linked b) pc image.1 image.2 grants
  rwa [Blocks.log,Crypto.AES128CTR.RISCV64.run_core] at path

#print axioms linked
#print axioms member
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Combination
