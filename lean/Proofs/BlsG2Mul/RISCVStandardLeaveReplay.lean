import Proofs.BlsG2Mul.RISCVStandardReturnFacts

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (execute observations DataGrants)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem leave_replay (entry s : CPU)
    (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt entry) s.mem)
    (executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s)
    (pc : s.pc = entry.pc + 230#64)
    (grants : DataGrants leave s) :
    Replay (imagesAt entry) s (observations leave s) (execute leave s) :=
  fragment_replay (checked_blocks entry).2.2.2.2.2.2.2.2.2.2 pc loaded executable grants

#print axioms leave_replay
end Crypto.BlsG2Mul.Standard.RISCV64
