import Proofs.Secp256k1LiftX.X86CopyRun
import Proofs.Secp256k1LiftX.Parity
import Proofs.X25519Invert.X86ExponentBranch

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.X25519.Invert.X86_64 (test_data testLowBit)

def loadLow : Instr := ⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 96)),5⟩
def xorTag : Instr := ⟨.bin .xor .q (.reg .rax) (.reg .r12),3⟩
def skipNegate : Instr := ⟨.jcc .e 73#64,2⟩

def parityCode := [loadLow,xorTag,testLowBit,skipNegate]

theorem parity_checked : checkPath 441 parityCode = true := by decide +kernel

def keep (s : Cpu) := sameParity (s.mem.readSize .q (s.regs.get .rsp + 96#64)) (s.regs.get .r12)

structure ParityResult (s t : Cpu) : Prop where
  memory : t.mem = s.mem
  pc : t.rip = s.rip + if keep s then 85#64 else 12#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  input : t.regs.get .rbp = s.regs.get .rbp
  output : t.regs.get .rbx = s.regs.get .rbx
  pool : t.regs.get .r15 = s.regs.get .r15
  tag : t.regs.get .r12 = s.regs.get .r12
  live : t.ms = none

private theorem loaded_low (s : Cpu) (live : s.ms = none) :
    step loadLow s = { s with
      regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get .rsp + 96#64)), rip := s.rip + 5#64 } := by
  rw [loadLow,step_mov_reg_mem .q .rax _ live rfl]
  simp [Value.writeView_q,fromReg,Ea.addr,Ea.offset]

private theorem xor_tag (s : Cpu) (live : s.ms = none) :
    step xorTag s = Crypto.P256.PointLoad.X86_64.assignLogic s .rax
      (s.regs.get .rax ^^^ s.regs.get .r12) 3 := by
  rw [xorTag,step_xor_reg_op .q .rax false (.reg .r12) live rfl]
  simp [Crypto.P256.PointLoad.X86_64.assignLogic,Crypto.P256.PointLoad.X86_64.assign,
    Cpu.readOperand,Cpu.getReg,Value.writeView_q,Value.trunc_q]

private theorem test_keeps (s : Cpu) (live : s.ms = none) : (step testLowBit s).regs = s.regs := by
  simp [testLowBit,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.locked,
    Cpu.readOperand,Cpu.getReg,Cpu.setRip,Cpu.setFlags,Cpu.undefBit]

theorem parity_result (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 85#64) = true) :
    ParityResult s (execute parityCode s) := by
  let x := step xorTag (step loadLow s)
  have xl : x.ms = none := by
    unfold x
    rw [xor_tag _ (by rw [loaded_low s live];exact live),loaded_low s live]
    exact live
  have p : x.rip = s.rip + 8#64 := by
    unfold x
    rw [xor_tag _ (by rw [loaded_low s live];exact live),loaded_low s live]
    change s.rip + 5#64 + 3#64 = _
    rw [BitVec.add_assoc];rfl
  let tested := step testLowBit x
  obtain ⟨flag,pc,tl,mem⟩ := test_data x xl
  have atBranch : tested.rip = s.rip + 10#64 := by
    rw [show tested.rip = _ from pc,p,BitVec.add_assoc];rfl
  have branch : step skipNegate tested = tested.setRip (tested.rip + if Cc.e.eval tested.flags then 75#64 else 2#64) := by
    rw [skipNegate,step_jcc .e _ tl (fun _ => by rw [atBranch];simpa only [BitVec.add_assoc,BitVec.reduceAdd] using target)]
    cases h : Cc.e.eval tested.flags <;> simp [h,Cpu.setRip,BitVec.add_assoc] <;> simp only [tested,and_self]
  have regs : tested.regs = x.regs := test_keeps x xl
  change ParityResult s (step skipNegate tested)
  rw [branch]
  have f : Cc.e.eval tested.flags = keep s := by
    rw [show Cc.e.eval tested.flags = _ from flag]
    unfold x
    rw [xor_tag _ (by rw [loaded_low s live];exact live),loaded_low s live]
    simp [Crypto.P256.PointLoad.X86_64.assignLogic,Crypto.P256.PointLoad.X86_64.assign,
      Regs.get_set_ne,keep,sameParity]
  have memory : tested.mem = x.mem := mem
  have h : tested.ms = none := tl
  constructor <;> simp (config := {decide := true}) [Cpu.setRip,regs,f,memory,h,atBranch,BitVec.add_assoc]
  all_goals first
    | split <;> rfl
    | unfold x; rw [xor_tag _ (by rw [loaded_low s live];exact live),loaded_low s live]
      simp [Crypto.P256.PointLoad.X86_64.assignLogic,Crypto.P256.PointLoad.X86_64.assign,Regs.get_set_ne]

end Crypto.Secp256k1.LiftX.X86_64
