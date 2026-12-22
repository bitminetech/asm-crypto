import Proofs.Secp256k1Verify.X86MatchReplay

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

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


open Sign.X86_64 (fetchWords reduction fetch_effect reduction_public fetch_public)

private theorem compare_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (vx : s.ms = none) (vy : t.ms = none) :
    parentTrace compareR s = parentTrace compareR t := by
  simp (config := {decide := true}) [compareR,parentTrace,ECDH.X86_64.observes,localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    fromReg,Ea.addr,Ea.offset,X86.step,Cpu.stopped,vx,vy,Cpu.readOperand,Cpu.writeOperand,Cpu.setFlags,
    Cpu.readMem,Cpu.setReg,Cpu.setRip,Cpu.undefBit,Regs.get_set_ne,BitVec.add_assoc,pc,sp]

attribute [local irreducible] runOps parentTrace

theorem CompareStart.paired {base a b s t} (h : CompareStart base a s) (g : CompareStart base b t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (pool : s.regs.get .r15 = t.regs.get .r15) :
    parentTrace checkX s = parentTrace checkX t := by
  have pc := h.pc.trans g.pc.symm
  have one := h.reduced
  have two := g.reduced
  have last := compare_public (s := runOps prefixX s) (t := runOps prefixX t)
    (by rw [one.pc,two.pc,pc]) (by rw [one.stack,two.stack,sp]) one.live two.live
  have fs := fetch_effect s 480 h.live
  have ft := fetch_effect t 480 g.live
  have eq := fetch_public 480 pc sp h.live g.live
  have red := reduction_public (s := runOps (fetchWords 480) s) (t := runOps (fetchWords 480) t)
    (by rw [fs.pc,ft.pc,pc])
    (by rw [fs.saved .r15 (by decide) (by decide) (by decide) (by decide),
      ft.saved .r15 (by decide) (by decide) (by decide) (by decide),pool]) fs.live ft.live
  change parentTrace (prefixX ++ compareR) s = parentTrace (prefixX ++ compareR) t
  rw [trace_append _ _ s,trace_append _ _ t,last,prefixX,trace_append _ _ s,trace_append _ _ t,eq,red]

end Crypto.Secp256k1.Verify.X86_64
