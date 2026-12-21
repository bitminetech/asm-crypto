import Proofs.KzgVerifyCellKzgProofBatch.RISCVRowReturn

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows.Edge

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path lower)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins li br mov add)

inductive Kind where
  | reject (proof : Bool)
  | beginLoop (proof : Bool)

def offset : Kind → Nat
  | .reject proof => next (if proof then .proofs else .commitments) false
  | .beginLoop proof => (site (if proof then .cells else .commitments)).stop

def code : Kind → List Op
  | .reject false => [li 10 13,ins (.jump (-40#64)) 2]
  | .reject true => [li 10 14,ins (.jump (-44#64)) 2]
  | .beginLoop _ => reset

def checked (b : Kind) :=
  Placed.checkFragment .verify (offset b) ((code b).map lower)

theorem linked (b : Kind) : checked b = true := by
  cases b <;> cases ‹Bool› <;> decide +kernel

def Grants (_c : Context) (b : Kind) (s : CPU) :=
  Crypto.AES128CTR.RISCV64.DataGrants ((code b).map lower) s

theorem replay {c : Context} (b : Kind) (s : CPU)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (observations (code b) s) (execute (code b) s) := by
  have path := Placed.fragment_replay (off := offset b) (ops := (code b).map lower)
    (linked b) pc image.1 image.2 grants
  rwa [Blocks.log,Crypto.AES128CTR.RISCV64.run_core] at path

#print axioms linked
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows.Edge
