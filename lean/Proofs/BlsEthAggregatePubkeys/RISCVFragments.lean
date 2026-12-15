import Proofs.BlsEthAggregatePubkeys.RISCVLinked

namespace Crypto.BlsEthAggregatePubkeys.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.X25519.Invert.RISCV64 (Op execute)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.BlsEthAggregatePubkeys.Image

set_option maxRecDepth 27000
set_option maxHeartbeats 21000000

private def referenceImages : Crypto.RISCV64.Linked.Images Part where
  bytes := fun _ => riscvInstructions
  address := fun _ => 0
  decoder := fun _ => Crypto.P256.PointMul.RISCV64.decodeChunk

theorem calls_exact :
    aggregateCall = [linkedCall riscvAggregateDelta 32] ∧
    compressCall = [linkedCall riscvCompressDelta 42] := by decide +kernel

theorem fragments (entry : CPU) :
    checkFragment (imagesAt entry) .main 0 capture = true ∧
    checkFragment (imagesAt entry) .main 32 aggregateCall = true ∧
    checkFragment (imagesAt entry) .main 36 gate = true ∧
    checkFragment (imagesAt entry) .main 38 compressArgs = true ∧
    checkFragment (imagesAt entry) .main 42 compressCall = true ∧
    checkFragment (imagesAt entry) .main 46 success = true ∧
    checkFragment (imagesAt entry) .main 48 restore = true := by
  change checkFragment referenceImages .main 0 capture = true ∧
    checkFragment referenceImages .main 32 aggregateCall = true ∧
    checkFragment referenceImages .main 36 gate = true ∧
    checkFragment referenceImages .main 38 compressArgs = true ∧
    checkFragment referenceImages .main 42 compressCall = true ∧
    checkFragment referenceImages .main 46 success = true ∧
    checkFragment referenceImages .main 48 restore = true
  decide +kernel

theorem call_replay (entry s : CPU) (target : Int) (off : Nat)
    (checked : checkFragment (imagesAt entry) .main off [linkedCall target off] = true)
    (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt entry) s.mem)
    (executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s)
    (pc : s.pc = entry.pc + BitVec.ofNat 64 off) :
    Crypto.RISCV64.Linked.Replay (imagesAt entry) s
      (Crypto.X25519.Invert.RISCV64.observations [linkedCall target off] s)
      (execute [linkedCall target off] s) := by
  apply Crypto.RISCV64.Linked.fragment_replay checked pc loaded executable
  simp [linkedCall, Crypto.X25519.Invert.RISCV64.DataGrants,
    Op.accesses, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses]

end Crypto.BlsEthAggregatePubkeys.RISCV64
