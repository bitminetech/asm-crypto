import Proofs.BlsG1Mul.RISCVStandardBlocks

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (checkFragment Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def initCounter := span 28 1

theorem init_counter_exact : initCounter = [scalar (.addi 19 0 255) 4] := by decide +kernel

private def referenceImages : Crypto.RISCV64.Linked.Images Image where
  bytes
    | .main => Crypto.BlsG1MulProfileImage.riscvInstructions
    | .add r => r.bytes
    | .double r => r.bytes
  address := fun _ => 0
  decoder
    | .main => Crypto.P256.PointMul.RISCV64.decodeChunk
    | .add _ | .double _ => decodeChild

theorem init_counter_checked (entry : CPU) :
    checkFragment (imagesAt entry) .main 74 initCounter = true := by
  change checkFragment referenceImages .main 74 initCounter = true
  decide +kernel

theorem init_counter_effect (s : CPU) :
    let t := execute initCounter s
    t.pc = s.pc + 4#64 ∧ t.reg 19#5 = 255#64 ∧ t.mem = s.mem ∧
      ∀ r, r ≠ 19#5 → t.reg r = s.reg r := by
  have effect : execute initCounter s = (s.advance 4).put 19#5 255#64 := by
    simp (config := {decide := true}) [init_counter_exact, execute, Op.step, scalar,
      Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      ]
    have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
    rw [zero, BitVec.zero_add]
  rw [effect]
  refine ⟨rfl, ?_, rfl, ?_⟩
  · simp [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]
  · intro r different
    simp only [Crypto.RISCV64.reg_put, if_neg different, Crypto.RISCV64.reg_advance]
    split
    · next zero => subst r; exact (Crypto.RISCV64.reg_zero s).symm
    · rfl

theorem init_counter_replay (entry s : CPU)
    (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt entry) s.mem)
    (executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s)
    (pc : s.pc = entry.pc + 74#64) :
    Replay (imagesAt entry) s (observations initCounter s) (execute initCounter s) := by
  apply fragment_replay (init_counter_checked entry) pc loaded executable
  simp (config := {decide := true}) [init_counter_exact, DataGrants, Op.accesses, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses]

#print axioms init_counter_effect
#print axioms init_counter_replay
end Crypto.BlsG1Mul.Standard.RISCV64
