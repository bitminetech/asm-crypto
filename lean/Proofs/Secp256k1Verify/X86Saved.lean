import Proofs.Secp256k1Verify.X86ScalarCode

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes DataGrants trace_append data_grants_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.X86_64 (limbs)

structure Saved (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp
  digest : t.regs.get .r13 = s.regs.get .r13
  signature : t.regs.get .r14 = s.regs.get .r14
  output : t.regs.get .rbx = s.regs.get .rbx
  pool : t.regs.get .r15 = s.regs.get .r15
  flag : t.regs.get .rbp = s.regs.get .rbp
  live : t.ms = none

theorem Saved.trans {s t u} (p : Saved s t) (q : Saved t u) : Saved s u :=
  ⟨q.stack.trans p.stack,q.digest.trans p.digest,q.signature.trans p.signature,q.output.trans p.output,q.pool.trans p.pool,q.flag.trans p.flag,q.live⟩

structure GateResult (s t : Cpu) (whereTo : BitVec 64) : Prop extends Saved s t where
  words : limbs t = limbs s
  memory : t.mem = s.mem
  pc : t.rip = whereTo

theorem reset_effect (s : Cpu) (live : s.ms = none) :
    let t := runOps resetFlag s
    t.rip = s.rip + 2#64 ∧ t.mem = s.mem ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rbp = 0#64 ∧ t.ms = none := by
  simp only [resetFlag,runOps,List.foldl_cons,List.foldl_nil]
  simp (config := {decide := true}) [X86.step,Cpu.stopped,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,
    Cpu.setReg,Cpu.setFlags,Cpu.undefBit,Cpu.setRip,Regs.get_set_ne,Regs.get_set_same,live,Value.writeView,Value.trunc]

theorem input_saved (src : Source) (s : Cpu) (live : s.ms = none) :
    Saved s (runOps (loadInput src) s) := by
  have h := read_input src s live
  exact ⟨h.saved .rsp (by decide) (by decide) (by decide) (by decide),
    h.saved .r13 (by decide) (by decide) (by decide) (by decide),
    h.saved .r14 (by decide) (by decide) (by decide) (by decide),
    h.saved .rbx (by decide) (by decide) (by decide) (by decide),
    h.saved .r15 (by decide) (by decide) (by decide) (by decide),
    h.saved .rbp (by decide) (by decide) (by decide) (by decide),h.live⟩

end Crypto.Secp256k1.Verify.X86_64
