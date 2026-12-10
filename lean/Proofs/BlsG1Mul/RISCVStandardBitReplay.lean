import Proofs.BlsG1Mul.RISCVStandardSelectTrace

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants dataGrants_append)
open Crypto.RISCV64.Linked (Replay fragment_replay)

set_option maxRecDepth 16000
set_option maxHeartbeats 5500000

theorem bit_partition : bitArgs = inspect ++ mask ++ selectSetup := by decide +kernel

theorem bit_grants (s : CPU) (i : Fin 256)
    (index : s.reg 19#5 = BitVec.ofNat 64 i.val)
    (access : (Access.read (Crypto.P256.PointMul.RISCV64.scalarLimb s i) .double).permitted s.mem = true) :
    DataGrants bitArgs s := by
  rw [bit_partition, List.append_assoc, dataGrants_append]
  refine ⟨?_, ?_⟩
  · rw [inspect_exact]
    exact Crypto.P256.PointMul.RISCV64.inspect_grants s i index access
  · simp (config := {decide := true}) [mask_exact, setup_exact, DataGrants, Op.accesses,
      Op.step, scalar, Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses]

theorem bit_replay (entry s : CPU)
    (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt entry) s.mem)
    (executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s)
    (pc : s.pc = entry.pc + 112#64) (i : Fin 256)
    (index : s.reg 19#5 = BitVec.ofNat 64 i.val)
    (access : (Access.read (Crypto.P256.PointMul.RISCV64.scalarLimb s i) .double).permitted s.mem = true) :
    Replay (imagesAt entry) s (observations bitArgs s) (execute bitArgs s) :=
  fragment_replay (checked_blocks entry).2.2.2.2.2.1 pc loaded executable (bit_grants s i index access)

#print axioms bit_partition
#print axioms bit_grants
#print axioms bit_replay
end Crypto.BlsG1Mul.Standard.RISCV64
