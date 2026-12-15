import Proofs.BlsAggregateKeys.RISCVLinked

namespace Crypto.BlsAggregateKeys.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.X25519.Invert.RISCV64 (Op execute)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.BlsAggregateKeys.Image

set_option maxRecDepth 27000
set_option maxHeartbeats 21000000

private def referenceImages : Crypto.RISCV64.Linked.Images Part where
  bytes := fun _ => riscvInstructions
  address := fun _ => 0
  decoder := fun _ => Crypto.P256.PointMul.RISCV64.decodeChunk

def setX := span 19 6
def writeX := span 25 6
def setY := span 31 5
def writeY := span 36 6
def setZ := span 42 2
def writeZ := span 44 4
def commitArgs := span 67 3
def writeOutput := span 70 6
def success := span 76 1

theorem calls_exact :
    validateCall = [linkedCall riscvValidateDelta 138] ∧
    addCall = [linkedCall riscvAddDelta 150] := by
  decide +kernel

theorem fragments (entry : CPU) :
    checkFragment (imagesAt entry) .main 0 capture = true ∧
    checkFragment (imagesAt entry) .main 44 setX = true ∧
    checkFragment (imagesAt entry) .main 62 writeX = true ∧
    checkFragment (imagesAt entry) .main 80 setY = true ∧
    checkFragment (imagesAt entry) .main 98 writeY = true ∧
    checkFragment (imagesAt entry) .main 116 setZ = true ∧
    checkFragment (imagesAt entry) .main 122 writeZ = true ∧
    checkFragment (imagesAt entry) .main 134 validateArgs = true ∧
    checkFragment (imagesAt entry) .main 138 validateCall = true ∧
    checkFragment (imagesAt entry) .main 142 gate = true ∧
    checkFragment (imagesAt entry) .main 144 addArgs = true ∧
    checkFragment (imagesAt entry) .main 150 addCall = true ∧
    checkFragment (imagesAt entry) .main 154 copyNext = true ∧
    checkFragment (imagesAt entry) .main 172 iterate = true ∧
    checkFragment (imagesAt entry) .main 182 commitArgs = true ∧
    checkFragment (imagesAt entry) .main 188 writeOutput = true ∧
    checkFragment (imagesAt entry) .main 206 success = true ∧
    checkFragment (imagesAt entry) .main 208 restore = true ∧
    checkFragment (imagesAt entry) .main 238 emptyList = true := by
  change checkFragment referenceImages .main 0 capture = true ∧
    checkFragment referenceImages .main 44 setX = true ∧
    checkFragment referenceImages .main 62 writeX = true ∧
    checkFragment referenceImages .main 80 setY = true ∧
    checkFragment referenceImages .main 98 writeY = true ∧
    checkFragment referenceImages .main 116 setZ = true ∧
    checkFragment referenceImages .main 122 writeZ = true ∧
    checkFragment referenceImages .main 134 validateArgs = true ∧
    checkFragment referenceImages .main 138 validateCall = true ∧
    checkFragment referenceImages .main 142 gate = true ∧
    checkFragment referenceImages .main 144 addArgs = true ∧
    checkFragment referenceImages .main 150 addCall = true ∧
    checkFragment referenceImages .main 154 copyNext = true ∧
    checkFragment referenceImages .main 172 iterate = true ∧
    checkFragment referenceImages .main 182 commitArgs = true ∧
    checkFragment referenceImages .main 188 writeOutput = true ∧
    checkFragment referenceImages .main 206 success = true ∧
    checkFragment referenceImages .main 208 restore = true ∧
    checkFragment referenceImages .main 238 emptyList = true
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

end Crypto.BlsAggregateKeys.RISCV64
