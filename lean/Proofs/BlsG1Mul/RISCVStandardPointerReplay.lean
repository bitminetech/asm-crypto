import Proofs.BlsG1Mul.RISCVStandardEntry

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem pointers_grants (s : CPU) : DataGrants enterPointers s := by
  simp (config := {decide := true}) [enterPointers, DataGrants, Op.accesses, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses]

theorem pointers_replay (entry s : CPU)
    (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt entry) s.mem)
    (executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s)
    (pc : s.pc = entry.pc + 36#64) :
    Replay (imagesAt entry) s (observations enterPointers s) (execute enterPointers s) := by
  have checked := pointers_checked entry
  rw [pointers_image] at checked
  exact fragment_replay checked pc loaded executable (pointers_grants s)

#print axioms pointers_replay
end Crypto.BlsG1Mul.Standard.RISCV64
