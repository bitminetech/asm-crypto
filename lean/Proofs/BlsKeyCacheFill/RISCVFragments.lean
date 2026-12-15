import Proofs.BlsKeyCacheFill.RISCVLinked

namespace Crypto.BlsKeyCacheFill.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.X25519.Invert.RISCV64 (Op execute)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.BlsKeyCacheFill.Image

set_option maxRecDepth 27000
set_option maxHeartbeats 21000000

private def referenceImages : Crypto.RISCV64.Linked.Images Part where
  bytes := fun _ => riscvInstructions
  address := fun _ => 0
  decoder := fun _ => Crypto.P256.PointMul.RISCV64.decodeChunk

theorem calls_exact : validateCall = [linkedCall riscvValidateDelta 138] := by decide +kernel

theorem fragments (entry : CPU) :
    checkFragment (imagesAt entry) .main 0 capture = true ∧
    checkFragment (imagesAt entry) .main 50 compareCount = true ∧
    checkFragment (imagesAt entry) .main 54 clipEnd = true ∧
    checkFragment (imagesAt entry) .main 56 checkEnd = true ∧
    checkFragment (imagesAt entry) .main 60 locate = true ∧
    checkFragment (imagesAt entry) .main 94 compareStart = true ∧
    checkFragment (imagesAt entry) .main 104 compareWord = true ∧
    checkFragment (imagesAt entry) .main 130 compareEnd = true ∧
    checkFragment (imagesAt entry) .main 134 validateArgs = true ∧
    checkFragment (imagesAt entry) .main 138 validateCall = true ∧
    checkFragment (imagesAt entry) .main 142 keyStart = true ∧
    checkFragment (imagesAt entry) .main 152 keyWord = true ∧
    checkFragment (imagesAt entry) .main 170 branch = true ∧
    checkFragment (imagesAt entry) .main 174 pointStart = true ∧
    checkFragment (imagesAt entry) .main 182 pointWord = true ∧
    checkFragment (imagesAt entry) .main 200 validEntry = true ∧
    checkFragment (imagesAt entry) .main 208 invalidEntry = true ∧
    checkFragment (imagesAt entry) .main 214 iterate = true ∧
    checkFragment (imagesAt entry) .main 218 restore = true := by
  change checkFragment referenceImages .main 0 capture = true ∧
    checkFragment referenceImages .main 50 compareCount = true ∧
    checkFragment referenceImages .main 54 clipEnd = true ∧
    checkFragment referenceImages .main 56 checkEnd = true ∧
    checkFragment referenceImages .main 60 locate = true ∧
    checkFragment referenceImages .main 94 compareStart = true ∧
    checkFragment referenceImages .main 104 compareWord = true ∧
    checkFragment referenceImages .main 130 compareEnd = true ∧
    checkFragment referenceImages .main 134 validateArgs = true ∧
    checkFragment referenceImages .main 138 validateCall = true ∧
    checkFragment referenceImages .main 142 keyStart = true ∧
    checkFragment referenceImages .main 152 keyWord = true ∧
    checkFragment referenceImages .main 170 branch = true ∧
    checkFragment referenceImages .main 174 pointStart = true ∧
    checkFragment referenceImages .main 182 pointWord = true ∧
    checkFragment referenceImages .main 200 validEntry = true ∧
    checkFragment referenceImages .main 208 invalidEntry = true ∧
    checkFragment referenceImages .main 214 iterate = true ∧
    checkFragment referenceImages .main 218 restore = true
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

end Crypto.BlsKeyCacheFill.RISCV64
