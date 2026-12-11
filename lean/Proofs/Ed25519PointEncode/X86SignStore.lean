import Proofs.Ed25519PointEncode.X86Code
import Proofs.Ed25519PublicKey.PointEncoding
import Proofs.X25519Add.X86Arithmetic

namespace Crypto.Ed25519.PointEncode.X86_64

open X86
open Crypto.Ed25519.PublicKey (setSignBit)
open Crypto.X25519.Add.X86_64 (memoryWords)

def encodeXLimb (s : Cpu) := memoryWords s (s.regs.get .rsp)
def encodeYLimb (s : Cpu) := memoryWords s (s.regs.get .rsp + 32#64)
def signCode := encodeFinishCode.take 5
def signStored (s : Cpu) := run signCode s

def loadSign : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩
def cutSign : Instr := ⟨.shift .shl .q (.reg .rcx) (.imm8 63#8), 4⟩
def mergeSign : Instr := ⟨.bin .or .q (.reg .rdx) (.reg .rcx), 3⟩

private abbrev projection (s : Cpu) := (s.regs, s.rip, s.mem, s.ms)

@[local simp] private theorem fullMask (w : Val) : w &&& Size.q.mask = w := BitVec.and_allOnes

theorem loadSignEffect (s : Cpu) (live : s.ms = none) :
    step loadSign s = {s with regs := s.regs.set .rcx (encodeXLimb s).low, rip := s.rip + 4#64} := by
  unfold loadSign
  rw [step_mov_reg_mem .q _ _ live rfl]
  simp [encodeXLimb, memoryWords, Ea.addr, Ea.offset, Value.writeView_q]

theorem cutSignEffect (s : Cpu) (live : s.ms = none) :
    projection (step cutSign s) =
      (s.regs.set .rcx (s.regs.get .rcx <<< (63 : Nat)), s.rip + 4#64, s.mem, none) := by
  simp (config := {decide := true}) [projection, cutSign, step, Cpu.stopped, live, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Flags.shiftCount,
    Value.trunc, Value.writeView]

theorem loadLocalEffect (s : Cpu) (dst : GPR) (off : Nat) (live : s.ms = none) :
    step (loadLocal dst off) s = {s with
      regs := s.regs.set dst (s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 off))
      rip := s.rip + 5#64} := by
  unfold loadLocal
  rw [step_mov_reg_mem .q _ _ live rfl]
  simp [Ea.addr, Ea.offset, Value.writeView_q]

theorem mergeSignEffect (s : Cpu) (live : s.ms = none) :
    projection (step mergeSign s) =
      (s.regs.set .rdx (s.regs.get .rdx ||| s.regs.get .rcx), s.rip + 3#64, s.mem, none) := by
  unfold mergeSign
  rw [step_or_reg_reg .q .rdx .rcx live]
  simp [projection, Cpu.getReg, Value.writeView_q, Value.trunc_q, live]

theorem storeOutputEffect (s : Cpu) (src : GPR) (off : Nat) (live : s.ms = none) :
    step (storeOutput src off) s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rbx + BitVec.ofNat 64 off) (s.regs.get src)
      rip := s.rip + BitVec.ofNat 64 (if off = 0 then 3 else 4)} := by
  unfold storeOutput
  rw [step_mov_mem_reg .q _ _ live rfl]
  simp [Ea.addr, Ea.offset, Cpu.getReg]

structure SignStoreView (s out : Cpu) : Prop where
  memory : out.mem = s.mem.writeSize .q (s.regs.get .rbx + 24#64) (setSignBit (encodeXLimb s) (encodeYLimb s)).high
  stack : out.regs.get .rsp = s.regs.get .rsp
  target : out.regs.get .rbx = s.regs.get .rbx
  status : out.regs.get .rax = s.regs.get .rax
  pc : out.rip = s.rip + 20#64
  live : out.ms = none

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem signStoredEffect (s : Cpu) (live : s.ms = none) : SignStoreView s (signStored s) := by
  let x := step loadSign s
  let shifted := step cutSign x
  let y := step (loadLocal .rdx 56) shifted
  let merged := step mergeSign y
  have a := loadSignEffect s live
  have b := cutSignEffect x ((congrArg Cpu.ms a).trans live)
  have c := loadLocalEffect shifted .rdx 56 (congrArg (fun v => v.2.2.2) b)
  have d := mergeSignEffect y ((congrArg Cpu.ms c).trans (congrArg (fun v => v.2.2.2) b))
  have store := storeOutputEffect merged .rdx 24 (congrArg (fun v => v.2.2.2) d)
  have shiftedRegs : shifted.regs = _ := congrArg Prod.fst b
  have shiftedMem : shifted.mem = x.mem := congrArg (fun v => v.2.2.1) b
  have shiftedPC : shifted.rip = _ := congrArg (fun v => v.2.1) b
  have mergedRegs : merged.regs = _ := congrArg Prod.fst d
  have mergedMem : merged.mem = y.mem := congrArg (fun v => v.2.2.1) d
  have mergedPC : merged.rip = _ := congrArg (fun v => v.2.1) d
  have mergedLive : merged.ms = none := congrArg (fun v => v.2.2.2) d
  change SignStoreView s (step (storeOutput .rdx 24) merged)
  rw [store]
  constructor <;> simp (config := {decide := true}) [mergedRegs, mergedMem, mergedPC, mergedLive,
    show y = _ from c, shiftedRegs, shiftedMem, shiftedPC, show x = _ from a, setSignBit, encodeXLimb,
    encodeYLimb, memoryWords, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

end Crypto.Ed25519.PointEncode.X86_64
