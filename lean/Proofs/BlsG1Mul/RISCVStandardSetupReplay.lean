import Proofs.BlsG1Mul.RISCVStandardCall

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (checkFragment Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (Op execute observations DataGrants)

set_option maxRecDepth 18000
set_option maxHeartbeats 11000000

private def referenceImages : Crypto.RISCV64.Linked.Images Image where
  bytes
    | .main => Crypto.BlsG1MulProfileImage.riscvInstructions
    | .add r => r.bytes
    | .double r => r.bytes
  address := fun _ => 0
  decoder
    | .main => Crypto.P256.PointMul.RISCV64.decodeChunk
    | .add _ | .double _ => decodeChild

theorem double_setup_checked (entry : CPU) :
    checkFragment (imagesAt entry) .main 78 doubleSetup = true := by
  change checkFragment referenceImages .main 78 (span 29 2) = true
  decide +kernel

theorem setup_grants (s : CPU) :
    DataGrants doubleSetup s ∧ DataGrants addArgs s ∧ DataGrants finalArgs s := by
  simp (config := {decide := true}) [double_exact, add_exact, final_exact, DataGrants, Op.accesses, Crypto.X25519.Invert.RISCV64.scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses]

theorem double_setup_replay (entry s : CPU)
    (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt entry) s.mem)
    (executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s)
    (pc : s.pc = entry.pc + 78#64) :
    Replay (imagesAt entry) s (observations doubleSetup s) (execute doubleSetup s) :=
  fragment_replay (double_setup_checked entry) pc loaded executable (setup_grants s).1

theorem add_setup_replay (entry s : CPU)
    (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt entry) s.mem)
    (executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s)
    (pc : s.pc = entry.pc + 178#64) :
    Replay (imagesAt entry) s (observations addArgs s) (execute addArgs s) :=
  fragment_replay (checked_blocks entry).2.2.2.2.2.2.2.1 pc loaded executable (setup_grants s).2.1

theorem final_setup_replay (entry s : CPU)
    (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt entry) s.mem)
    (executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s)
    (pc : s.pc = entry.pc + 194#64) :
    Replay (imagesAt entry) s (observations finalArgs s) (execute finalArgs s) :=
  fragment_replay (checked_blocks entry).2.2.2.2.2.2.2.2.2.1 pc loaded executable (setup_grants s).2.2

#print axioms double_setup_replay
#print axioms add_setup_replay
#print axioms final_setup_replay
end Crypto.BlsG1Mul.Standard.RISCV64
