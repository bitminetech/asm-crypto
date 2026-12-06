import Proofs.BlsG1AddAffine.X86CopyOne

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 4500000

namespace Crypto.BlsG1AddAffine.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords slice slice_valid slice_inside)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

def oneDisplacement (site : Nat) : Val :=
  BitVec.ofInt 64 ((64680 : Int) - site - 7)

def oneAddress (site : Nat) : Instr :=
  ⟨.lea .q .rcx {ripRel := true, disp := oneDisplacement site},7⟩

def oneSetup (site target : Nat) : List Instr :=
  [oneAddress site,⟨.lea .q .rdx (fromReg .rbx (BitVec.ofNat 64 target)), if target = 0 then 3 else 4⟩]

def emitOneCode (site target : Nat) := oneSetup site target ++ transfer 6

theorem one_sites :
    checkFragment 0x102 (emitOneCode 0x102 96) = true ∧
    checkFragment 0x289 (emitOneCode 0x289 0) = true ∧
    checkFragment 0x2c1 (emitOneCode 0x2c1 48) = true := by decide +kernel

private theorem one_address (s : Cpu) (site : Nat) (live : s.ms = none) :
    step (oneAddress site) s =
      {s with regs := s.regs.set .rcx (s.rip+7#64+oneDisplacement site), rip := s.rip+7#64} := by
  simp [oneAddress,step,Op.lockIllegal,Operand.locked,Cpu.stopped,live,Cpu.setReg,Cpu.setRip,
    Ea.addr,Ea.offset,Value.writeView_q]

private theorem one_start {base : Val} {s : Cpu} {site target : Nat} (pc : s.rip = base+BitVec.ofNat 64 site)
    (live : s.ms = none) :
    let t := execute (oneSetup site target) s
    t.regs.get .rcx = (oneRegion base).base ∧ t.regs.get .rdx = s.regs.get .rbx + BitVec.ofNat 64 target ∧
    t.mem = s.mem ∧ t.rip = s.rip+7#64+BitVec.ofNat 64 (if target = 0 then 3 else 4) ∧
    t.regs.get .rbx = s.regs.get .rbx ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none := by
  simp (config := {decide := true}) [oneSetup,execute,one_address _ _ live,lea_reg,live,Regs.get_set_ne,Regs.get_set_same]
  rw [pc,oneDisplacement]
  change base+BitVec.ofNat 64 site+7#64+BitVec.ofInt 64 (64680 - (site : Int) - 7) = base+64624#64+56#64
  rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
  congr 1
  change BitVec.ofInt 64 (site : Int) + (BitVec.ofInt 64 7 + BitVec.ofInt 64 (64680 - (site : Int) - 7)) =
    BitVec.ofInt 64 64680
  rw [← BitVec.ofInt_add,← BitVec.ofInt_add]
  congr 1
  omega

structure OneWritten {base : Val} (c : Invocation base) (s out : Cpu) (site target : Nat) : Prop where
  pc : out.rip = base+BitVec.ofNat 64 (site+7+(if target = 0 then 3 else 4)+46)
  mem : byteView out.mem = copyWords (byteView s.mem)
    ((layout c.cpu).destination+BitVec.ofNat 64 target) (oneRegion base).base 6
  stack : out.regs.get .rsp = s.regs.get .rsp
  dest : out.regs.get .rbx = (layout c.cpu).destination
  live : out.ms = none
  placed : Placed base out
  frame : ∀ p, ¬(slice (pointRegion (layout c.cpu).destination) target 48).Contains p → out.mem.read p = s.mem.read p

theorem emit_one {base : Val} (c : Invocation base) {s : Cpu} {site target : Nat}
    (checked : checkFragment site (emitOneCode site target) = true)
    (pc : s.rip = base+BitVec.ofNat 64 site) (dst : s.regs.get .rbx = (layout c.cpu).destination)
    (live : s.ms = none) (placed : Placed base s) (fits : target+48 ≤ 144) :
    let ops := emitOneCode site target
    let out := execute ops s
    LinkedReplay (family base) c.authority s (wrapperEvents ops s) out ∧ OneWritten c s out site target := by
  let mid := execute (oneSetup site target) s
  obtain ⟨pool,write,memory,after,bx,sp,active⟩ := one_start (target := target) pc live
  let outRegion := slice (pointRegion (layout c.cpu).destination) target 48
  have outValid : outRegion.Valid := slice_valid _ _ _ c.outputValid fits (by decide)
  have own (p : Val) (hit : outRegion.Contains p) : (pointRegion (layout c.cpu).destination).Contains p :=
    slice_inside _ _ _ c.outputValid fits (by decide) p hit
  have oneValid : (oneRegion base).Valid := slice_valid _ _ _ c.poolValid (by change _ ≤ 104; decide) (by decide)
  have inPool (p : Val) (hit : (oneRegion base).Contains p) : (poolRegion base).Contains p :=
    slice_inside _ _ _ c.poolValid (by change _ ≤ 104; decide) (by decide) p hit
  have source : copiedRegion (mid.regs.get .rcx) 6 = oneRegion base := by
    change copiedRegion ((execute (oneSetup site target) s).regs.get .rcx) 6 = _
    rw [pool]
    rfl
  have dest : copiedRegion (mid.regs.get .rdx) 6 = outRegion := by
    change copiedRegion ((execute (oneSetup site target) s).regs.get .rdx) 6 = _
    rw [write,dst]
    rfl
  obtain ⟨done, grants⟩ := transfer_field c.authority mid active (source.symm ▸ oneValid)
    (dest.symm ▸ outValid)
    (by rw [dest,source]; exact fun p h => c.outPool p ⟨own p h.1,inPool p h.2⟩)
    (by rw [source]; exact fun p h => c.readPool p (inPool p h))
    (by rw [dest]; exact fun p h => c.writeOutput p (own p h)) 6 (by decide)
  have allGrants : DataGrants c.authority (emitOneCode site target) s := by
    rw [emitOneCode,data_grants_append]
    exact ⟨⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,grants⟩
  have equation : execute (emitOneCode site target) s = execute (transfer 6) mid :=
    execute_append _ _ _
  have value := done.value
  rw [show mid.regs.get .rcx = _ from pool,show mid.regs.get .rdx = _ from write,dst,
    show mid.mem = s.mem from memory] at value
  have outLive : (execute (emitOneCode site target) s).ms = none := equation.symm ▸ done.live
  obtain ⟨_,path,_,rfl⟩ := wrapper_replay checked pc (placed.images .wrapper)
    (c.codeRights .wrapper) allGrants outLive
  refine ⟨path,⟨?_,equation.symm ▸ value,?_,?_,outLive,placed.after path c.codeRights,?_⟩⟩
  · rw [equation,done.pc,show mid.rip = _ from after,pc]
    simp only [BitVec.add_assoc, BitVec.ofNat_add]
    rfl
  · rw [equation,done.saved .rsp (by decide),show mid.regs.get .rsp = _ from sp]
  · rw [equation,done.saved .rbx (by decide),show mid.regs.get .rbx = _ from bx,dst]
  · intro p away
    rw [equation,← byteView_read _ p,value]
    exact (read8_of_cell p (writeWords_outside _ _ _ _ p (caller_outside_delta _ outValid p away))).trans
      (byteView_read s.mem p)

end Crypto.BlsG1AddAffine.X86_64
