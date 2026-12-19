import Proofs.Secp256k1Verify.RISCVBlocks
import Proofs.Secp256k1Verify.RISCVArgs

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (DataGrants)

set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private theorem args_listed : ∀ j : Fin 8,
    (argsOffset j,argsFirst j,(args (scalarAt j)).length) ∈ blocks := by decide +kernel

theorem args_public (op : Scalar) {s t : CPU} (pc : s.pc = t.pc) :
    observations (args op) s = observations (args op) t := by
  rcases op with ⟨left,_ | b,dst⟩
  all_goals simp (config := {decide := true}) [args,observations,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,pc]

private theorem args_data (op : Scalar) (s : CPU) : DataGrants (args op) s := by
  rcases op with ⟨left,_ | b,dst⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  · exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem args_replay (j : Fin 8) {base s} (pc : s.pc = base + BitVec.ofNat 64 (argsOffset j))
    (code : Loaded (program base) s.mem)
    (exec : CodeGrants VerifyImage.RISCV64.instructions base s) :
    Replay (program base) s (observations (args (scalarAt j)) s)
      (runOps (args (scalarAt j)) s) := by
  have h := block_checked base (args_listed j) (args_bytes j).1
  exact fragment_replay h pc code exec (args_data _ s)

end Crypto.Secp256k1.Verify.RISCV64
