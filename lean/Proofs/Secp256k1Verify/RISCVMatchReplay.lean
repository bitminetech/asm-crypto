import Proofs.Secp256k1Verify.RISCVCheckX

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations_append DataGrants dataGrants_append observations)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.Poly1305.RISCV64 (CodeGrants)
open AES128GHASH.RV64 (LoadRegs load_be_grants)

set_option maxRecDepth 26000
set_option maxHeartbeats 2500000

open Crypto.Secp256k1.PublicKey (orderWords)


open Sign.RISCV64 (fetchWords reduction fetch_effect reduction_public fetch_public Readable reduction_grants run_append)

private theorem short_load {s : CPU} (h : Readable s.mem (s.reg 2 + 480#64)) :
    DataGrants (fetchWords 480 2) s := by
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  simp [CPU.reg,BitVec.add_assoc] at a b c d
  simp (config := {decide := true}) [fetchWords,DataGrants,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc,a,b,c,d]


private theorem compare_grants {s : CPU} (h : Readable s.mem (s.reg 2 + 544#64)) :
    DataGrants compareR s := by
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  simp [CPU.reg,BitVec.add_assoc] at a b c d
  simp (config := {decide := true}) [compareR,DataGrants,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc,a,b,c,d]


theorem CompareStart.replay {base s} (h : CompareStart base s) :
    Replay (program base) s (observations checkX s) (runOps checkX s) := by
  have c := h.context
  refine fragment_replay (compare_checked base) h.pc c.point.code c.point.exec ?_
  change DataGrants (prefixX ++ compareR) s
  rw [dataGrants_append]
  refine ⟨?_,compare_grants ?_⟩
  · rw [prefixX,dataGrants_append]
    have f := fetch_effect s 480 2
    refine ⟨short_load (c.read_slot 480 (by decide) (by decide)),reduction_grants ?_⟩
    rw [f.memory,f.table]
    exact c.read_pool
  · rw [h.reduced.stack,h.reduced.memory]
    exact c.read_slot 544 (by decide) (by decide)

end Crypto.Secp256k1.Verify.RISCV64
