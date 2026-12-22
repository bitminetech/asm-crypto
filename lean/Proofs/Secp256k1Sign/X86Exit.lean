import Proofs.Secp256k1Sign.Exit
import Proofs.Secp256k1Sign.X86Input
import Proofs.ModularAdd.X86AddEffect

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.Poly1305.X86_64 (execute_append loadWord)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.X86_64 (byteView_read64)
open Crypto.Secp256k1.PublicKey (orderWords orderWords_value)
open ECDH.X86_64 (parentTrace observes trace_append)

set_option maxRecDepth 22000
set_option maxHeartbeats 4200000

def exhaustion : List Instr :=
  [⟨.mov .d (.reg .rax) (.imm 22), 5⟩,
   ⟨.bin .test .d (.reg .r12) (.reg .r12), 3⟩,⟨.jcc .e 0xf7, 6⟩]

def fetchWords (off : Val) : List Instr :=
  [loadWord .r8 .rsp off 8, loadWord .r9 .rsp (off + 8#64) 8,
   loadWord .r10 .rsp (off + 16#64) 8, loadWord .r11 .rsp (off + 24#64) 8]

def overflow : List Instr :=
  [⟨.mov .d (.reg .rax) (.imm 23), 5⟩,⟨.jcc .ae 0xb1, 6⟩]

def recovery := (fetchWords 128 ++ compareModulus) ++ overflow

theorem exit_bytes (os) :
    span os 368 3 = exhaustion ∧ span os 371 14 = recovery ∧ span os 397 4 = fetchWords 160 ∧
    span os 267 4 = fetchWords 712 ∧ span os 338 4 = fetchWords 808 := by
  cases os <;> decide +kernel

structure Terminal (s t : Cpu) (code jump : Val) : Prop where
  status : t.regs.get .rax = code
  pc : t.rip = s.rip + jump
  memory : t.mem = s.mem
  live : t.ms = none
  saved : ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r

theorem exhaustion_effect (s : Cpu) (full : Bool) (flag : s.regs.get .r12 = bit64 full)
    (live : s.ms = none) (target : canonical (s.rip + 0x105#64) = true) :
    Terminal s (runOps exhaustion s) 22 (if full then 14#64 else 0x105#64) := by
  simp only [exhaustion,runOps,List.foldl_cons,List.foldl_nil]
  rw [step_jcc]
  · simp (config := {decide := true}) [X86.step,Cpu.stopped,live,
      Cpu.readOperand,Cpu.getReg,Cpu.setReg,Cpu.writeOperand,Cpu.setRip,
      Cpu.setFlags,Cpu.undefBit,Regs.get_set_ne,BitVec.add_assoc,Cc.eval,Flags.logic,Flags.fromResult,
      Value.isZero,flag]
    refine ⟨?_,?_,rfl,rfl,?_⟩
    · simp [Regs.get_set_same,Value.writeView,Value.trunc,Size.mask]
    · cases full <;> simp [bit64,Value.trunc,Size.mask]
    · intro j h; simp [Regs.get_set_ne,h.symm]
  · simp [X86.step,Cpu.stopped,live,Op.lockIllegal,Operand.locked,wellFormed2,Operand.isMem,
      Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Cpu.undefBit]
  · intro _
    simpa [X86.step,Cpu.stopped,live,Op.lockIllegal,Operand.locked,wellFormed2,Operand.isMem,
      Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,BitVec.add_assoc] using target

theorem overflow_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 188#64) = true) :
    Terminal s (runOps overflow s) 23 (if s.flags.cf then 11#64 else 188#64) := by
  simp only [overflow,runOps,List.foldl_cons,List.foldl_nil]
  rw [step_jcc]
  · simp [X86.step,Cpu.stopped,live,Op.lockIllegal,Operand.locked,wellFormed2,Operand.isMem,
      Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Cc.eval,BitVec.add_assoc]
    refine ⟨?_,?_,rfl,rfl,?_⟩
    · simp [Cpu.readOperand,Regs.get_set_same,Value.writeView,Value.trunc,Size.mask]
    · cases s.flags.cf <;> simp
    · intro j h; simp [Regs.get_set_ne,h.symm]
  · simp [X86.step,Cpu.stopped,live,Op.lockIllegal,Operand.locked,wellFormed2,Operand.isMem,
      Cpu.writeOperand,Cpu.setReg,Cpu.setRip]
  · intro _
    simpa [X86.step,Cpu.stopped,live,Op.lockIllegal,Operand.locked,wellFormed2,Operand.isMem,
      Cpu.writeOperand,Cpu.setReg,Cpu.setRip,BitVec.add_assoc] using target

structure Fetched (s t : Cpu) (off : Val) : Prop where
  words : limbs t = readLimbs s.mem (s.regs.get .rsp + off)
  pc : t.rip = s.rip + 32#64
  memory : t.mem = s.mem
  live : t.ms = none
  saved : ∀ r, r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → t.regs.get r = s.regs.get r

theorem fetch_effect (s : Cpu) (off : Val) (live : s.ms = none) : Fetched s (runOps (fetchWords off) s) off := by
  simp only [fetchWords,runOps,List.foldl_cons,List.foldl_nil]
  simp (config := {decide := true}) [loadWord,fromReg,wellFormed2,Operand.isMem,Op.lockIllegal,Operand.locked,X86.step,Cpu.stopped,live,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,Ea.addr,Ea.offset,
    BitVec.add_assoc]
  refine ⟨?_,rfl,rfl,rfl,?_⟩
  · simp (config := {decide := true}) [limbs,readLimbs,Regs.get_set_ne,Regs.get_set_same,
      byteView_read64,BitVec.add_assoc]
  · intro j a b c d
    simp [Regs.get_set_ne,a.symm,b.symm,c.symm,d.symm]

structure Recovery (s t : Cpu) : Prop where
  pc : t.rip = s.rip + if (readLimbs s.mem (s.regs.get .rsp + 128#64)).value < order then 70#64 else 247#64
  status : t.regs.get .rax = 23#64
  words : limbs t = readLimbs s.mem (s.regs.get .rsp + 128#64)
  memory : t.mem = s.mem
  live : t.ms = none
  saved : ∀ r, r ≠ .rax → r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → t.regs.get r = s.regs.get r

attribute [local irreducible] runOps

theorem recovery_effect (s : Cpu) (live : s.ms = none) (table : modulusWordsAt s = orderWords)
    (target : canonical (s.rip + 247#64) = true) : Recovery s (runOps recovery s) := by
  let a := runOps (fetchWords 128) s
  let t := runOps compareModulus a
  have f : Fetched s a 128 := fetch_effect _ _ live
  have cmp : Comparison a t := compare_effect a f.live
  have pc : t.rip = s.rip + 59#64 := by rw [cmp.pc,f.pc]; simp [BitVec.add_assoc]
  have n : modulusWordsAt a = orderWords := by
    rw [← table]; simp (config := {decide := true}) [modulusWordsAt,f.memory,f.saved]
  have last := overflow_effect t cmp.live (by rw [pc]; simpa [BitVec.add_assoc] using target)
  rw [recovery,execute_append,execute_append]
  refine ⟨?_,last.status,?_,last.memory.trans (cmp.memory.trans f.memory),last.live,?_⟩
  · have below : t.flags.cf = true ↔ (readLimbs s.mem (s.regs.get .rsp + 128#64)).value < order := by
      rw [cmp.borrow,Crypto.Kzg.FrFromBytes.borrow_limbs,f.words,n,orderWords_value]
      rfl
    rw [last.pc,pc]
    simp only [below,BitVec.add_assoc]
    split <;> rfl
  · change limbs (runOps overflow t) = readLimbs s.mem (s.regs.get .rsp + 128)
    rw [← f.words]
    simp (config := {decide := true}) [limbs,last.saved,cmp.saved]
  · intro j ax i k l m
    exact (last.saved j ax).trans ((cmp.saved j ax).trans (f.saved j i k l m))

end Crypto.Secp256k1.Sign.X86_64
