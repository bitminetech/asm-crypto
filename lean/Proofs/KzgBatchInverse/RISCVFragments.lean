import Proofs.KzgBatchInverse.RISCVCalls
import Proofs.KzgBatchInverse.RISCVLinked

namespace Crypto.Kzg.BatchInverse.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.X25519.Invert.RISCV64 (Op execute)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.Kzg.BatchInverse.Image

set_option maxRecDepth 27000
set_option maxHeartbeats 42000000

private def referenceImages : Crypto.RISCV64.Linked.Images Part where
  bytes := fun _ => riscvInstructions
  address := fun _ => 0
  decoder := fun _ => Crypto.P256.PointMul.RISCV64.decodeChunk

structure Fragments (entry : CPU) : Prop where
  initOK : checkFragment (imagesAt entry) .main 0 init = true
  gateOK : checkFragment (imagesAt entry) .main 74 gate = true
  forwardBodyOK : checkFragment (imagesAt entry) .main 78 forwardBody = true
  forwardArgsOK : checkFragment (imagesAt entry) .main 144 forwardArgs = true
  forwardCallOK : checkFragment (imagesAt entry) .main 150 forwardCall = true
  saveProductOK : checkFragment (imagesAt entry) .main 154 saveProduct = true
  forwardStepOK : checkFragment (imagesAt entry) .main 170 forwardStep = true
  inverseArgsOK : checkFragment (imagesAt entry) .main 174 inverseArgs = true
  inverseCallOK : checkFragment (imagesAt entry) .main 178 inverseCall = true
  backGateOK : checkFragment (imagesAt entry) .main 182 backGate = true
  lookupOK : checkFragment (imagesAt entry) .main 186 lookup = true
  skipZeroOK : checkFragment (imagesAt entry) .main 230 skipZero = true
  outputArgsOK : checkFragment (imagesAt entry) .main 248 outputArgs = true
  outputCallOK : checkFragment (imagesAt entry) .main 254 outputCall = true
  saveOutputOK : checkFragment (imagesAt entry) .main 258 saveOutput = true
  suffixArgsOK : checkFragment (imagesAt entry) .main 282 suffixArgs = true
  suffixCallOK : checkFragment (imagesAt entry) .main 288 suffixCall = true
  backStepOK : checkFragment (imagesAt entry) .main 292 backStep = true
  restoreOK : checkFragment (imagesAt entry) .main 310 restore = true

theorem fragments (entry : CPU) : Fragments entry := by
  constructor
  · change checkFragment referenceImages .main 0 init = true
    decide +kernel
  · change checkFragment referenceImages .main 74 gate = true
    decide +kernel
  · change checkFragment referenceImages .main 78 forwardBody = true
    decide +kernel
  · change checkFragment referenceImages .main 144 forwardArgs = true
    decide +kernel
  · change checkFragment referenceImages .main 150 forwardCall = true
    decide +kernel
  · change checkFragment referenceImages .main 154 saveProduct = true
    decide +kernel
  · change checkFragment referenceImages .main 170 forwardStep = true
    decide +kernel
  · change checkFragment referenceImages .main 174 inverseArgs = true
    decide +kernel
  · change checkFragment referenceImages .main 178 inverseCall = true
    decide +kernel
  · change checkFragment referenceImages .main 182 backGate = true
    decide +kernel
  · change checkFragment referenceImages .main 186 lookup = true
    decide +kernel
  · change checkFragment referenceImages .main 230 skipZero = true
    decide +kernel
  · change checkFragment referenceImages .main 248 outputArgs = true
    decide +kernel
  · change checkFragment referenceImages .main 254 outputCall = true
    decide +kernel
  · change checkFragment referenceImages .main 258 saveOutput = true
    decide +kernel
  · change checkFragment referenceImages .main 282 suffixArgs = true
    decide +kernel
  · change checkFragment referenceImages .main 288 suffixCall = true
    decide +kernel
  · change checkFragment referenceImages .main 292 backStep = true
    decide +kernel
  · change checkFragment referenceImages .main 310 restore = true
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

end Crypto.Kzg.BatchInverse.RISCV64
