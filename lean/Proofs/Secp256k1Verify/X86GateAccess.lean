import Proofs.Secp256k1Verify.X86BoundR
import Proofs.Secp256k1Verify.X86BoundS
import Proofs.Secp256k1Verify.X86Zero
import Proofs.Secp256k1Verify.X86Verdict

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
open Sign.X86_64 (Allowed accesses compareModulus compareWord)
open Crypto.Poly1305.X86_64 (dataEvents data_grants_of_events localAccesses loadWord)

theorem source_grants (src : Source) {a : Authority} {s : Cpu} (live : s.ms = none)
    (h : Allowed a false (src.address s)) : DataGrants a (loadInput src) s := by
  have events : dataEvents (loadInput src) s = some (accesses false (src.address s)) := by
    cases src <;> simp (config := {decide := true}) [loadInput,loadLimb,Source.address,Source.off,Source.base,
      Source.first,Source.width,accesses,dataEvents,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,loadWord,fromReg,Ea.addr,Ea.offset,X86.step,
      Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,BitVec.add_assoc]
  apply DataGrants.of_legacy _ (data_grants_of_events events h.granted)
  cases src <;> decide +kernel

theorem zero_grants (first : Bool) (a : Authority) (s : Cpu) :
    DataGrants a (zeroGate first) s :=
  ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem boundR_grants {a : Authority} {s : Cpu} (live : s.ms = none)
    (h : Allowed a false (s.regs.get .r15)) : DataGrants a boundR s := by
  have events : dataEvents boundR s = some (accesses false (s.regs.get .r15)) := by
    simp (config := {decide := true}) [boundR,compareModulus,compareWord,accesses,dataEvents,
      localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      X86.step,Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,
      Cpu.setFlags,BitVec.add_assoc,fromReg,Ea.addr,Ea.offset,Regs.get_set_ne,Regs.get_set_same]
  apply DataGrants.of_legacy _ (data_grants_of_events events h.granted)
  decide +kernel

theorem boundS_grants {a : Authority} {s : Cpu} (live : s.ms = none)
    (h : Allowed a false (s.rip + 6305#64)) : DataGrants a boundS s := by
  have events : dataEvents boundS s = some (accesses false (s.rip + 6305#64)) := by
    simp (config := {decide := true}) [boundS,loadHalf,compareHalf,halfWord,loadWord,accesses,dataEvents,
      localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      X86.step,Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,
      Cpu.setFlags,BitVec.add_assoc,fromReg,Ea.addr,Ea.offset,Regs.get_set_ne,Regs.get_set_same]
  apply DataGrants.of_legacy _ (data_grants_of_events events h.granted)
  decide +kernel

end Crypto.Secp256k1.Verify.X86_64
