import Proofs.Secp256k1Sign.X86ExitAccess
import Proofs.Secp256k1Sign.X86MacCopy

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

theorem save_tag_public (key : Bool) {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (vs : s.ms = none) (vt : t.ms = none) :
    parentTrace (saveTag key) s = parentTrace (saveTag key) t := by
  simp (config := {decide := true}) [saveTag,parentTrace,observes,localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    X86.step,Cpu.stopped,vs,vt,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.locked,
    Cpu.readOperand,Cpu.writeOperand,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setRip,fromReg,
    Ea.addr,Ea.offset,Regs.get_set_ne,Regs.get_set_same,sp,pc]

def tagEvents (sp : Val) (key : Bool) : List DataAccess :=
  let dst := sp + if key then 24#64 else 88#64
  let src := sp + 392#64
  [⟨false,src,8⟩,⟨true,dst,8⟩,⟨false,src + 8#64,8⟩,⟨true,dst + 8#64,8⟩,
   ⟨false,src + 16#64,8⟩,⟨true,dst + 16#64,8⟩,⟨false,src + 24#64,8⟩,⟨true,dst + 24#64,8⟩]

theorem save_tag_grants (key : Bool) {s : Cpu} {a : Authority} (live : s.ms = none)
    (r : Allowed a false (s.regs.get .rsp + 392#64))
    (w : Allowed a true (s.regs.get .rsp + if key then 24#64 else 88#64)) :
    DataGrants a (saveTag key) s := by
  have h : dataEvents (saveTag key) s = some (tagEvents (s.regs.get .rsp) key) := by
    simp (config := {decide := true}) [saveTag,dataEvents,tagEvents,localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      X86.step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.locked,
      Cpu.readOperand,Cpu.writeOperand,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setRip,fromReg,
      Ea.addr,Ea.offset,Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]
  apply DataGrants.of_legacy (by cases key <;> decide +kernel)
  apply data_grants_of_events h
  intro event inside
  have both : event ∈ accesses false (s.regs.get .rsp + 392#64) ∨
      event ∈ accesses true (s.regs.get .rsp + if key then 24#64 else 88#64) := by
    simp only [tagEvents,accesses,List.mem_cons,List.not_mem_nil,or_false] at inside ⊢
    tauto
  exact both.elim (r.granted event) (w.granted event)

theorem save_tag_replay (j : MacIndex) {os base s a}
    (pc : s.rip = base + BitVec.ofNat 64 (returnOffset j))
    (code : BoundCode os base a s) (live : s.ms = none)
    (r : Allowed a false (s.regs.get .rsp + 392#64))
    (w : Allowed a true (s.regs.get .rsp + if replacesKey j then 24#64 else 88#64)) :
    LinkedReplay (family os base) a s (parentTrace (saveTag (replacesKey j)) s)
      (runOps (saveTag (replacesKey j)) s) := by
  obtain ⟨bytes,listed,_⟩ := save_tag_bytes os j
  exact fragment_replay (block_checked os listed bytes) pc code.loaded code.rights
    (save_tag_grants _ live r w) (save_tag_effect _ _ live).live

end Crypto.Secp256k1.Sign.X86_64
