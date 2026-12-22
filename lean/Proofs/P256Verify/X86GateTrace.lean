import Proofs.P256Verify.X86GateAccess

namespace Crypto.P256.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes DataGrants trace_append data_grants_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)
open ECDH.X86_64 (combine)
open Sign.X86_64 (compareModulus compareWord)
open Crypto.Poly1305.X86_64 (loadWord)

theorem resetFlag_public {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace resetFlag s = parentTrace resetFlag t := by
  simp (config := {decide := true}) [resetFlag,parentTrace,observes,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,

    pc]

theorem zeroGate_public (first : Bool) {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace (zeroGate first) s = parentTrace (zeroGate first) t := by
  simp (config := {decide := true}) [zeroGate,combine,parentTrace,observes,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,X86.step,Cpu.stopped,ls,lt,Cpu.readOperand,
    Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,Cpu.setFlags,
    BitVec.add_assoc,pc,Regs.get_set_ne,Regs.get_set_same]

theorem boundR_public {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none)
    (pool : s.regs.get .r15 = t.regs.get .r15) :
    parentTrace boundR s = parentTrace boundR t := by
  simp (config := {decide := true}) [boundR,compareModulus,compareWord,pool,parentTrace,observes,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,X86.step,Cpu.stopped,ls,lt,Cpu.readOperand,
    Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,Cpu.setFlags,
    BitVec.add_assoc,fromReg,pc,Ea.addr,Ea.offset,Regs.get_set_ne,Regs.get_set_same]

theorem boundS_public {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none)
    (pool : s.regs.get .r15 = t.regs.get .r15) :
    parentTrace boundS s = parentTrace boundS t := by
  simp (config := {decide := true}) [boundS,compareModulus,compareWord,pool,parentTrace,observes,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,X86.step,Cpu.stopped,ls,lt,Cpu.readOperand,
    Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,Cpu.setFlags,
    BitVec.add_assoc,fromReg,pc,Ea.addr,Ea.offset,Regs.get_set_ne,Regs.get_set_same]

end Crypto.P256.Verify.X86_64
