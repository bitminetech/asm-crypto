import Proofs.KzgVerifyCellKzgProofBatch.ScaleAdvance

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Scaling
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open EthLib.Cryptography.Kzg (CosetEvals)
open EthLib.Cryptography.Bls (Fr)
open BatchInverse (words residue slot scalar_same)
open FrInverse (encodeValue encoded_canonical)
open Table (Room)
open CellRow (make)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

open Accumulator (temporary temporary_info temporary_point temporary_column)

variable {l : Layout} {v : Input} {a : Values} {es : Array CosetEvals}
  {k : Stack} {m n t : Arm64.Memory} {i j : Nat}

open Crypto.HMACSHA256.ARM64 (writeWords)

def init (m : Arm64.Memory) (p : Address) :=
  writeWords m p (fun i => if i = 0 then 64 else 0) 4

theorem init_stored (r : Room l v k) (m : Arm64.Memory) :
    BatchInverse.Stored (exponent l v) m (init m (exponent l v).base) 64 :=
  BatchInverse.write_block m (exponent l v) (exponent_info r).1.valid rfl
    (fun i => if i = 0 then 64 else 0)

theorem temp_base (l : Layout) (v : Input) :
    (temporary l v).base = l.work + 8#64 + 262176#64 := by
  rw [BitVec.add_assoc];rfl

theorem address (l : Layout) (v : Input) :
    (exponent l v).base = l.work + 8#64 + 262208#64 := by
  rw [BitVec.add_assoc];rfl

#print axioms init_stored
#print axioms temp_base
#print axioms address
end Crypto.Kzg.VerifyCellKzgProofBatch.Scaling
