import Proofs.KzgVerifyBlobKzgProofBatch.ARMAdditionPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.G1Fft (HasPoint)
open EthLib.Cryptography.Bls (G1)
open Differences (tmp)
open Addition (Inputs)

namespace GeneratorMul

def limit (_ctx : Context) := Crypto.Kzg.G1Fft.ARM64.Session.Multiply.cost
#print axioms limit
end GeneratorMul

namespace PointAdd

def limit (_ctx : Context) := Crypto.BlsG1Add.Standard.ARM64.Ambient.Fft.cost
#print axioms limit
end PointAdd
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64
