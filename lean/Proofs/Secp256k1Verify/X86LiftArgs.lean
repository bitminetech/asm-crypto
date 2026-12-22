import Proofs.Secp256k1Verify.X86LiftCode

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
open Crypto.P256.PointLoad.X86_64 (moveArgument)

def pointed (s : Cpu) := runOps pointers (framed s)

structure Pointed (base : BitVec 64) (s t : Cpu) : Prop where
  pc : t.rip = base + 43#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 888#64
  input : t.regs.get .rdi = s.regs.get .rdi
  dest : t.regs.get .rsi = s.regs.get .rsp - 888#64
  key : t.regs.get .r12 = s.regs.get .rdi
  digest : t.regs.get .r13 = s.regs.get .rsi
  signature : t.regs.get .r14 = s.regs.get .rdx
  output : t.regs.get .rbx = s.regs.get .rcx
  order : t.regs.get .r15 = base + 6192#64
  memory : t.mem = (framed s).mem
  live : t.ms = none

private theorem pointer_effect (s : Cpu) (live : s.ms = none) :
    let t := runOps pointers s
    t.rip = s.rip + 26#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rdi = s.regs.get .rdi ∧
    t.regs.get .rsi = s.regs.get .rsp ∧
    t.regs.get .r12 = s.regs.get .rdi ∧
    t.regs.get .r13 = s.regs.get .rsi ∧
    t.regs.get .r14 = s.regs.get .rdx ∧
    t.regs.get .rbx = s.regs.get .rcx ∧
    t.regs.get .r15 = s.rip + 6175#64 ∧
    t.mem = s.mem ∧
    t.ms = none := by
  simp only [pointers, runOps, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) [fromReg, moveArgument, X86.step, Cpu.stopped, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
    Cpu.setReg, Cpu.setRip, Regs.get_set_same, Regs.get_set_ne, Ea.offset, BitVec.add_assoc]

theorem pointers_public {s t : Cpu} (pc : s.rip = t.rip) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace pointers s = parentTrace pointers t := by
  simp [pointers, fromReg, parentTrace, observes, moveArgument, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    X86.step, Cpu.stopped, liveS, liveT, Op.lockIllegal, Operand.locked, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, pc]

attribute [local irreducible] runOps framed pointed

theorem pointed_effect {base a s} (c : Initial base a s) : Pointed base s (pointed s) := by
  have f := framed_effect s c.live
  obtain ⟨vpc,vstack,vinput,vdest,vkey,vdigest,vsignature,voutput,vorder,vmemory,vlive⟩ := pointer_effect (framed s) f.live
  unfold pointed
  refine ⟨vpc.trans ?_,
    vstack.trans ?_,
    vinput.trans ?_,
    vdest.trans ?_,
    vkey.trans ?_,
    vdigest.trans ?_,
    vsignature.trans ?_,
    voutput.trans ?_,
    vorder.trans ?_,
    vmemory,
    vlive⟩
  all_goals simp (config := {decide := true}) [f.pc,f.regs,Regs.get_set_ne,Regs.get_set_same,c.pc,BitVec.add_assoc]

end Crypto.Secp256k1.Verify.X86_64
