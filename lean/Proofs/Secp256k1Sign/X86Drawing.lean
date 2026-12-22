import Proofs.Secp256k1Sign.X86ExitAccess
import Proofs.Secp256k1Sign.X86Blocks

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.Baseline (Authority)
open ECDH.X86_64 (DataGrants data_grants_append parentTrace)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (dataEvents DataPermitted data_grants_of_events localAccesses loadWord execute_append)

set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Secp256k1.PublicKey (orderWords)

def drawCode := loadInput .nonce ++ nonce

private theorem draw_data (s : Cpu) (live : s.ms = none) :
    dataEvents (loadInput .nonce) s = some (accesses false (s.regs.get .rsp + 88#64)) := by
  simp (config := {decide := true}) [loadInput,loadLimb,Source.off,Source.width,Source.first,Source.base,
    accesses,dataEvents,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess,loadWord,fromReg,Ea.addr,Ea.offset,X86.step,Cpu.stopped,live,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,BitVec.add_assoc]

private theorem order_data (s : Cpu) (live : s.ms = none) :
    dataEvents compareModulus s = some (accesses false (s.regs.get .r15)) := by
  simp (config := {decide := true}) [compareModulus,compareWord,accesses,
    dataEvents,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,X86.step,Cpu.stopped,live,
    Cpu.readOperand,Cpu.writeOperand,
    Cpu.getReg,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Regs.get_set_ne,BitVec.add_assoc]

theorem draw_grants {a : Authority} {s : Cpu} (live : s.ms = none)
    (v : Allowed a false (s.regs.get .rsp + 88#64)) (pool : Allowed a false (s.regs.get .r15)) :
    DataGrants a drawCode s := by
  have h := read_input .nonce s live
  have n : Allowed a false ((runOps (loadInput .nonce) s).regs.get .r15) := by
    rw [h.saved _ (by decide) (by decide) (by decide) (by decide)]; exact pool
  simp only [drawCode,nonce,data_grants_append]
  refine ⟨?_,⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩⟩
  · exact DataGrants.of_legacy (by decide +kernel) (data_grants_of_events (draw_data _ live) v.granted)
  · exact DataGrants.of_legacy (by decide +kernel) (data_grants_of_events (order_data _ h.live) n.granted)
  all_goals
    repeat' first | exact trivial | refine And.intro ⟨[],rfl,by simp⟩ ?_

theorem draw_replay {os base s a} (pc : s.rip = base + 0x4ce#64)
    (code : BoundCode os base a s) (live : s.ms = none)
    (table : modulusWordsAt s = orderWords)
    (v : Allowed a false (s.regs.get .rsp + 88#64)) (pool : Allowed a false (s.regs.get .r15)) :
    LinkedReplay (family os base) a s (parentTrace drawCode s) (runOps drawCode s) := by
  have h := read_input .nonce s live
  have checked := block_checked os (off := 0x4ce) (by decide +kernel) (nonce_input_bytes os)
  apply fragment_replay checked pc code.loaded code.rights (draw_grants live v pool)
  rw [execute_append]
  exact (nonce_effect _ h.live (h.table.trans table)).live

end Crypto.Secp256k1.Sign.X86_64
