import Proofs.Secp256k1Verify.RISCVLiftCode

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.RISCV64 (Access Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations observations_append dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Sign.RISCV64 (run_append)


def pointed (s : CPU) := runOps pointers (framed s)

structure Pointed (base : BitVec 64) (s t : CPU) : Prop where
  pc : t.pc = base + 76#64
  stack : t.reg 2 = s.reg 2 - 944#64
  input : t.reg 10 = s.reg 10
  dest : t.reg 11 = s.reg 2 - 944#64
  key : t.reg 9 = s.reg 10
  digest : t.reg 18 = s.reg 11
  signature : t.reg 19 = s.reg 12
  output : t.reg 20 = s.reg 13
  order : t.reg 25 = base + 6176#64
  memory : t.mem = (framed s).mem

private theorem pointer_effect (s : CPU) :
    let t := runOps pointers s
    t.pc = s.pc + 20#64 ∧
    t.reg 2 = s.reg 2 ∧
    t.reg 10 = s.reg 10 ∧
    t.reg 11 = s.reg 2 ∧
    t.reg 9 = s.reg 10 ∧
    t.reg 18 = s.reg 11 ∧
    t.reg 19 = s.reg 12 ∧
    t.reg 20 = s.reg 13 ∧
    t.reg 25 = s.pc + 6120#64 ∧
    t.mem = s.mem := by
  simp (config := {decide := true}) [pointers, runOps, scalar, Crypto.Poly1305.RISCV64.scalar,
    Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

theorem pointers_public {s t : CPU} (pc : s.pc = t.pc) :
    observations pointers s = observations pointers t := by
  simp (config := {decide := true}) [pointers, observations, scalar, Op.accesses, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, pc]

attribute [local irreducible] runOps framed pointed

theorem pointed_effect {base s} (c : Initial base s) : Pointed base s (pointed s) := by
  have regs : (framed s).regs = (s.put 2 (s.reg 2 - 944#64)).regs := by
    unfold framed
    exact (save_effect s).1
  have pc : (framed s).pc = s.pc + 56#64 := by unfold framed; exact (save_effect s).2.1
  have read (r : Reg) : (framed s).reg r = (s.put 2 (s.reg 2 - 944#64)).reg r := by
    simp only [CPU.reg, regs]
  obtain ⟨vpc,vstack,vinput,vdest,vkey,vdigest,vsignature,voutput,vorder,vmemory⟩ := pointer_effect (framed s)
  unfold pointed
  refine ⟨vpc.trans ?_,
    vstack.trans ?_,
    vinput.trans ?_,
    vdest.trans ?_,
    vkey.trans ?_,
    vdigest.trans ?_,
    vsignature.trans ?_,
    voutput.trans ?_,
    vorder.trans ?_,
    vmemory⟩
  all_goals simp (config := {decide := true}) [read,Crypto.RISCV64.reg_put,pc,c.pc,BitVec.add_assoc]

end Crypto.Secp256k1.Verify.RISCV64
