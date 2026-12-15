import Proofs.KzgBatchInverse.RISCVGrants

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)




open Crypto.RISCV64 (Addr)

theorem trace_cat (a b : List Op) (s : CPU) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append, observations, execute, List.foldl_cons, ih]

theorem block_public (k : Transfer) (s t : CPU)
    (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5)
    (out : k = .output → s.reg 22#5 = t.reg 22#5) :
    observations (copyBlock k) s = observations (copyBlock k) t := by
  simp (config := {decide := true}) [CPU.reg] at sp out
  cases k <;> simp (config := {decide := true}) [observations,oneWord,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,copyBlock,pc,sp,out,
    Crypto.RISCV64.Width.load,Crypto.RISCV64.Width.store]

theorem block_length (k : Transfer) (s : CPU) : (observations (copyBlock k) s).length = 8 := by
  cases k <;> rfl

end Crypto.Kzg.BatchInverse.RISCV64
