import Proofs.Secp256k1Sign.X86ExitAccess
import Proofs.Secp256k1Sign.X86MacSetup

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

open ECDH.X86_64 (observes)

theorem setup_mac_public (kind : HeaderKind) {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (vs : s.ms = none) (vt : t.ms = none) :
    parentTrace (setupMac kind) s = parentTrace (setupMac kind) t := by
  cases kind <;> simp (config := {decide := true}) [setupMac,parentTrace,observes,localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    X86.step,Cpu.stopped,vs,vt,
    Cpu.readOperand,Cpu.writeOperand,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setRip,fromReg,
    Ea.addr,Ea.offset,Regs.get_set_ne,sp,pc]

structure MacWrites (a : Authority) (s : Cpu) : Prop where
  sep : DataPermitted a ⟨true,s.regs.get .rsp + 120#64,1⟩
  len : DataPermitted a ⟨true,s.regs.get .rsp + 80#64,8⟩
  cap : DataPermitted a ⟨true,s.regs.get .rsp + 192#64,8⟩

theorem setup_mac_grants (kind : HeaderKind) {s : Cpu} {a : Authority} (live : s.ms = none)
    (w : MacWrites a s) : DataGrants a (setupMac kind) s := by
  let sp := s.regs.get .rsp
  let events : List DataAccess := [⟨true,sp + 80#64,8⟩,⟨true,sp + 192#64,8⟩]
  have h : dataEvents (setupMac kind) s =
      some (if kind = .update then ⟨true,sp + 120#64,1⟩ :: events else events) := by
    cases kind <;> simp (config := {decide := true}) [setupMac,dataEvents,events,sp,localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      X86.step,Cpu.stopped,live,
      Cpu.readOperand,Cpu.writeOperand,Cpu.writeMem,Cpu.getReg,Cpu.setRip,fromReg,
      Ea.addr,Ea.offset,BitVec.add_assoc]
  apply DataGrants.of_legacy (by cases kind <;> decide +kernel)
  apply data_grants_of_events h
  intro e inside
  split at inside
  · simp [events] at inside
    rcases inside with rfl|rfl|rfl
    · exact w.sep
    · exact w.len
    · exact w.cap
  · simp [events] at inside
    rcases inside with rfl|rfl
    · exact w.len
    · exact w.cap

theorem setup_mac_replay (j : MacIndex) {os base s a}
    (pc : s.rip = base + BitVec.ofNat 64 (setupOffset j))
    (code : BoundCode os base a s) (live : s.ms = none)
    (w : MacWrites a s) :
    LinkedReplay (family os base) a s (parentTrace (setupMac (macKind j)) s)
      (runOps (setupMac (macKind j)) s) := by
  obtain ⟨bytes,listed,_⟩ := setup_mac_bytes os j
  exact fragment_replay (block_checked os listed bytes) pc code.loaded code.rights
    (setup_mac_grants _ live w) (setup_mac_effect _ _ live).live

end Crypto.Secp256k1.Sign.X86_64
