import Proofs.Secp256k1Verify.RISCVMatchReplay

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


open Sign.RISCV64 (fetchWords reduction fetch_effect reduction_public fetch_public)

private theorem compare_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
     :
    observations compareR s = observations compareR t := by
  change s.regs[2] = t.regs[2] at sp
  simp (config := {decide := true}) [compareR,observations,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,pc,sp]

attribute [local irreducible] runOps observations

theorem CompareStart.paired {base s t} (h : CompareStart base s) (g : CompareStart base t)
    (sp : s.reg 2 = t.reg 2) (pool : s.reg 25 = t.reg 25) :
    observations checkX s = observations checkX t := by
  have pc := h.pc.trans g.pc.symm
  have one := h.reduced
  have two := g.reduced
  have last := compare_public (s := runOps prefixX s) (t := runOps prefixX t)
    (by rw [one.pc,two.pc,pc]) (by rw [one.stack,two.stack,sp])
  have fs := fetch_effect s 480 2
  have ft := fetch_effect t 480 2
  have eq := fetch_public 480 2 pc sp
  have red := reduction_public (s := runOps (fetchWords 480 2) s) (t := runOps (fetchWords 480 2) t)
    (by rw [fs.pc,ft.pc,pc])
    (by rw [fs.table,ft.table,pool])
  change observations (prefixX ++ compareR) s = observations (prefixX ++ compareR) t
  rw [observations_append _ _ s,observations_append _ _ t,last,prefixX,observations_append _ _ s,observations_append _ _ t,eq,red]

end Crypto.Secp256k1.Verify.RISCV64
