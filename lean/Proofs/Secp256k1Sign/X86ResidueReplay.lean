import Proofs.Secp256k1Sign.X86ExitAccess
import Proofs.Secp256k1Sign.X86Residue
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

theorem fetch_grants {a : Authority} {s : Cpu} (off : Val) (live : s.ms = none)
    (w : Allowed a false (s.regs.get .rsp + off)) : DataGrants a (fetchWords off) s := by
  have events : dataEvents (fetchWords off) s = some (accesses false (s.regs.get .rsp + off)) := by
    simp (config := {decide := true}) [fetchWords,loadWord,accesses,dataEvents,localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      fromReg,Ea.addr,Ea.offset,X86.step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.locked,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,BitVec.add_assoc]
  apply DataGrants.of_legacy _ (data_grants_of_events events w.granted)
  rfl

theorem reduction_grants {a : Authority} {s : Cpu} (live : s.ms = none)
    (h : Allowed a false (s.regs.get .r15)) : DataGrants a reduction s := by
  have events : dataEvents reduction s = some (accesses false (s.regs.get .r15)) := by
    simp (config := {decide := true}) [reduction,subtractOrder,chooseReduced,accesses,dataEvents,
      localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      X86.step,Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,
      Cpu.setFlags,BitVec.add_assoc,fromReg,Ea.addr,Ea.offset,Regs.get_set_ne]
  apply DataGrants.of_legacy _ (data_grants_of_events events h.granted)
  decide +kernel

theorem residue_grants {a : Authority} {s : Cpu} (live : s.ms = none)
    (rx : Allowed a false (s.regs.get .rsp + 712#64)) (pool : Allowed a false (s.regs.get .r15)) :
    DataGrants a residueHead s := by
  have f := fetch_effect s 712 live
  rw [residueHead,data_grants_append,data_grants_append]
  refine ⟨⟨fetch_grants _ live rx,reduction_grants f.live ?_⟩,?_⟩
  · rw [f.saved .r15 (by decide) (by decide) (by decide) (by decide)]
    exact pool
  · exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

attribute [local irreducible] runOps parentTrace

theorem residue_replay {os base s a} (pc : s.rip = base + 0x589#64)
    (code : BoundCode os base a s) {b : Bool} (h : ResidueInput s b)
    (rx : Allowed a false (s.regs.get .rsp + 712#64)) (pool : Allowed a false (s.regs.get .r15))
    (w : Allowed a true (s.regs.get .rsp + 776#64)) :
    LinkedReplay (family os base) a s (parentTrace residueCode s) (runOps residueCode s) := by
  have check := block_checked os (off := 0x589) (by decide +kernel) (residue_bytes os)
  have head := residue_head h
  have front := fragment_replay check pc code.loaded code.rights (residue_grants h.live rx pool) head.live
  have checked := block_checked os (off := 0x5e6) (by decide +kernel) (store_bytes os).2.2.2.1
  have q : (runOps residueHead s).rip = base + 0x5e6#64 := by rw [head.pc,pc,BitVec.add_assoc];rfl
  have data := store_grants (a := a) 776 head.live (by rw [head.stack];exact w)
  have bound := front.keeps_code ⟨code.rights.code,code.rights.separate⟩ code.loaded
  rw [residueCode,trace_append,execute_append]
  exact front.append (fragment_replay checked q bound code.rights data (store_effect _ _ head.live).live)

theorem residue_public {s t : Cpu} {b c} (h : ResidueInput s b) (g : ResidueInput t c)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (base : s.regs.get .r15 = t.regs.get .r15) :
    parentTrace residueCode s = parentTrace residueCode t := by
  have a := residue_head h
  have d := residue_head g
  have store := store_public 776 (s := runOps residueHead s) (t := runOps residueHead t)
    (by rw [a.pc,d.pc,pc]) (by rw [a.stack,d.stack,sp]) a.live d.live
  rw [residueCode,trace_append _ _ s,trace_append _ _ t,store]
  apply congrArg (· ++ _)
  have fs := fetch_effect s 712 h.live
  have ft := fetch_effect t 712 g.live
  have eq := fetch_public 712 pc sp h.live g.live
  have red := reduction_public (s := runOps (fetchWords 712) s) (t := runOps (fetchWords 712) t)
    (by rw [fs.pc,ft.pc,pc])
    (by rw [fs.saved .r15 (by decide) (by decide) (by decide) (by decide),
      ft.saved .r15 (by decide) (by decide) (by decide) (by decide),base]) fs.live ft.live
  have u := reduction_effect _ fs.live (fetched_table fs h.table)
  have v := reduction_effect _ ft.live (fetched_table ft g.table)
  have pair := (pick_public (s := runOps reduction (runOps (fetchWords 712) s))
    (t := runOps reduction (runOps (fetchWords 712) t)) (by rw [u.pc,v.pc,fs.pc,ft.pc,pc]) u.live v.live).1
  rw [residueHead,trace_append _ _ s,trace_append _ _ t,execute_append,execute_append,pair,
    trace_append _ _ s,trace_append _ _ t,eq,red]

end Crypto.Secp256k1.Sign.X86_64
