import Proofs.Secp256k1Sign.X86ExitAccess
import Proofs.Secp256k1Sign.X86Stage
import Proofs.Secp256k1Sign.X86PointArgs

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

open ECDH.X86_64 (trace_append)

theorem store_grants {a : Authority} {s : Cpu} (off : Val) (live : s.ms = none)
    (w : Allowed a true (s.regs.get .rsp + off)) : DataGrants a (storeWords off) s := by
  have events : dataEvents (storeWords off) s = some (accesses true (s.regs.get .rsp + off)) := by
    simp [storeWords,accesses,dataEvents,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,
      X86.step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.locked,
      Cpu.readOperand,Cpu.writeOperand,Cpu.writeMem,Cpu.getReg,Cpu.setRip,BitVec.add_assoc]
  apply DataGrants.of_legacy _ (data_grants_of_events events w.granted)
  rfl

attribute [local irreducible] runOps parentTrace

theorem stage_replay {os base s a} (pc : s.rip = base + 0x4ce#64)
    (code : BoundCode os base a s) (live : s.ms = none)
    (table : modulusWordsAt s = orderWords)
    (v : Allowed a false (s.regs.get .rsp + 88#64)) (pool : Allowed a false (s.regs.get .r15))
    (w : Allowed a true (s.regs.get .rsp + 488#64)) :
    LinkedReplay (family os base) a s (parentTrace stageCode s) (runOps stageCode s) := by
  have front := draw_replay pc code live table v pool
  have h := draw_effect s live table
  have checked := block_checked os (off := 0x537) (by decide +kernel) (store_bytes os).2.2.1
  have q : (runOps drawCode s).rip = base + 0x537#64 := by rw [h.pc,pc,BitVec.add_assoc];rfl
  have data := store_grants (a := a) 488 h.live (by rw [h.stack];exact w)
  have bound := front.keeps_code ⟨code.rights.code,code.rights.separate⟩ code.loaded
  rw [stageCode,trace_append,execute_append]
  exact front.append (fragment_replay checked q bound code.rights data (store_effect _ _ h.live).live)

theorem stage_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (base : s.regs.get .r15 = t.regs.get .r15) (vs : s.ms = none) (vt : t.ms = none)
    (ns : modulusWordsAt s = orderWords) (nt : modulusWordsAt t = orderWords) :
    parentTrace stageCode s = parentTrace stageCode t := by
  have u := draw_effect s vs ns
  have z := draw_effect t vt nt
  have paired := draw_public .linux pc sp base vs vt
  rw [nonce_input_bytes] at paired
  change parentTrace drawCode s = parentTrace drawCode t at paired
  rw [stageCode,trace_append,trace_append,paired]
  exact congrArg (parentTrace drawCode t ++ ·) (store_public 488 (by rw [u.pc,z.pc,pc])
    (by rw [u.stack,z.stack,sp]) u.live z.live)

end Crypto.Secp256k1.Sign.X86_64
