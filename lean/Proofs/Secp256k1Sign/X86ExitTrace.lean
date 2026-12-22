import Proofs.Secp256k1Sign.X86Exit

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.Poly1305.X86_64 (execute_append loadWord)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Secp256k1.PublicKey (orderWords)
open ECDH.X86_64 (parentTrace observes trace_append)

set_option maxRecDepth 19000
set_option maxHeartbeats 2500000

theorem exhaustion_public {s t : Cpu} (pc : s.rip = t.rip) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace exhaustion s = parentTrace exhaustion t := by
  simp [exhaustion,parentTrace,observes,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    X86.step,Cpu.stopped,liveS,liveT,Op.lockIllegal,Operand.locked,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,pc]

theorem fetch_public (off : Val) {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace (fetchWords off) s = parentTrace (fetchWords off) t := by
  simp (config := {decide := true}) [fetchWords,parentTrace,observes,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    loadWord,fromReg,Ea.addr,Ea.offset,X86.step,Cpu.stopped,liveS,liveT,Op.lockIllegal,Operand.locked,
    wellFormed2,Operand.isMem,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,pc,sp]

private theorem overflow_public {s t : Cpu} (pc : s.rip = t.rip) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace overflow s = parentTrace overflow t := by
  simp [overflow,parentTrace,observes,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    X86.step,Cpu.stopped,liveS,liveT,Op.lockIllegal,Operand.locked,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,pc]

attribute [local irreducible] runOps parentTrace

theorem recovery_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (pool : s.regs.get .r15 = t.regs.get .r15) (liveS : s.ms = none) (liveT : t.ms = none)
    (tableS : modulusWordsAt s = orderWords) (tableT : modulusWordsAt t = orderWords)
    (target : canonical (s.rip + 247#64) = true)
    (same : (readLimbs s.mem (s.regs.get .rsp + 128#64)).value < order ↔
      (readLimbs t.mem (t.regs.get .rsp + 128#64)).value < order) :
    parentTrace recovery s = parentTrace recovery t ∧ (runOps recovery s).rip = (runOps recovery t).rip := by
  have a := fetch_effect s 128 liveS
  have b := fetch_effect t 128 liveT
  have ap : (runOps (fetchWords 128) s).rip = (runOps (fetchWords 128) t).rip := by rw [a.pc,b.pc,pc]
  have table := (a.saved .r15 (by decide) (by decide) (by decide) (by decide)).trans
    (pool.trans (b.saved .r15 (by decide) (by decide) (by decide) (by decide)).symm)
  have u := compare_effect _ a.live
  have v := compare_effect _ b.live
  have mid : (runOps compareModulus (runOps (fetchWords 128) s)).rip =
      (runOps compareModulus (runOps (fetchWords 128) t)).rip := by rw [u.pc,v.pc,ap]
  constructor
  · simp only [recovery,trace_append,execute_append,fetch_public _ pc sp liveS liveT,
      compare_modulus_public ap table a.live b.live,overflow_public mid u.live v.live]
  · rw [(recovery_effect s liveS tableS target).pc,(recovery_effect t liveT tableT (pc ▸ target)).pc]
    simp only [pc,same]

end Crypto.Secp256k1.Sign.X86_64
