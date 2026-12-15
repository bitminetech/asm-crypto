import Proofs.Secp256k1ECDH.X86SerializeBytes

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator encode)

open X86
open Crypto.ChaCha20.X86_64 (fromReg)

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

open Crypto.ChaCha20.X86_64 (execute)

def tagged (s : Cpu) := execute outputTag s

def yLow (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp + 256#64)
def tagValue (s : Cpu) := ((yLow s &&& 1#64) + 2#64).setWidth 8

structure Tagged (s t : Cpu) : Prop where
  memory : t.mem = s.mem.write (s.regs.get .rbp) (tagValue s)
  stack : t.regs.get .rsp = s.regs.get .rsp
  pointer : t.regs.get .rbp = s.regs.get .rbp
  pc : t.rip = s.rip + 17#64
  live : t.ms = none

open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.Secp256k1.PointMul.X86_64 (maskLowBit)

def prefixBit : Instr := ⟨.bin .or .d (.reg .rax) (.imm 2), 3⟩
def storeTag : Instr := ⟨.mov .b (.mem (fromReg .rbp 0)) (.reg .rax), 3⟩

private abbrev view (s : Cpu) : Regs × Val × Mem × Option MsErr := (s.regs, s.rip, s.mem, s.ms)

private theorem mask_low (s : Cpu) (live : s.ms = none) :
    view (step maskLowBit s) = (s.regs.set .rax (s.regs.get .rax &&& 1#64), s.rip + 3#64, s.mem, none) := by
  simp [view, maskLowBit, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Operand.locked, Op.lockIllegal,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Value.trunc, BitVec.and_assoc,
    show 1#64 &&& Size.d.mask = 1#64 from rfl, show Size.d.mask &&& 1#64 = 1#64 from rfl]

private theorem set_prefix (s : Cpu) (live : s.ms = none) :
    view (step prefixBit s) =
      (s.regs.set .rax (((s.regs.get .rax &&& Size.d.mask) ||| 2#64) &&& Size.d.mask), s.rip + 3#64, s.mem, none) := by
  simp [view, prefixBit, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Operand.locked, Op.lockIllegal,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Value.trunc, BitVec.and_assoc,
    show 2#64 &&& Size.d.mask = 2#64 from rfl, show Size.d.mask &&& Size.d.mask = Size.d.mask from rfl]

private theorem store_tag (s : Cpu) (live : s.ms = none) :
    view (step storeTag s) = (s.regs, s.rip + 3#64,
      s.mem.write (s.regs.get .rbp) ((s.regs.get .rax).setWidth 8), none) := by
  simp [view, storeTag, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip, fromReg, Ea.addr, Ea.offset,
    Mem.writeSize, Mem.writeN, Value.trunc, Size.bytes, Size.mask, BitVec.add_zero]
  all_goals congr 1
  exact BitVec.and_allOnes

private theorem prefix_value (x : Val) :
    (((x &&& 1#64 &&& Size.d.mask) ||| 2#64) &&& Size.d.mask).setWidth 8 =
      ((x &&& 1#64) + 2#64).setWidth 8 := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases x.getLsbD 0 <;> decide +kernel

theorem tag_effect (s : Cpu) (live : s.ms = none) : Tagged s (tagged s) := by
  let a := step (loadWord .rax .rsp 256 8) s
  let b := step maskLowBit a
  let c := step prefixBit b
  let d := step storeTag c
  have ha : view a = (s.regs.set .rax (yLow s), s.rip + 8#64, s.mem, none) := by
    unfold a
    rw [load_word_effect _ _ _ _ _ live]
    simp [view, yLow, live]
  have hb : view b = _ := mask_low a (congrArg (fun p => p.2.2.2) ha)
  have hc : view c = _ := set_prefix b (congrArg (fun p => p.2.2.2) hb)
  have hd : view d = _ := store_tag c (congrArg (fun p => p.2.2.2) hc)
  simp only [view, Prod.mk.injEq] at ha hb hc hd
  change Tagged s d
  constructor
  · rw [hd.2.2.1, hc.2.2.1, hb.2.2.1, ha.2.2.1, hc.1, hb.1, ha.1]
    simp only [Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rbp), prefix_value, tagValue]
  · rw [hd.1, hc.1, hb.1, ha.1]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · rw [hd.1, hc.1, hb.1, ha.1]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · rw [hd.2.1, hc.2.1, hb.2.1, ha.2.1]
    simp only [BitVec.add_assoc]
    rfl
  · exact hd.2.2.2

def readY (s : Cpu) := step (loadWord .rax .rsp 256 8) s
def maskedY (s : Cpu) := step maskLowBit (readY s)
def prefixedY (s : Cpu) := step prefixBit (maskedY s)

theorem tag_stages (s : Cpu) (live : s.ms = none) :
    (readY s).rip = s.rip + 8#64 ∧ (maskedY s).rip = s.rip + 11#64 ∧
    (prefixedY s).rip = s.rip + 14#64 ∧ (prefixedY s).regs.get .rbp = s.regs.get .rbp := by
  let a := step (loadWord .rax .rsp 256 8) s
  let b := step maskLowBit a
  let c := step prefixBit b
  let d := step storeTag c
  have ha : view a = (s.regs.set .rax (yLow s), s.rip + 8#64, s.mem, none) := by
    unfold a
    rw [load_word_effect _ _ _ _ _ live]
    simp [view, yLow, live]
  have hb : view b = _ := mask_low a (congrArg (fun p => p.2.2.2) ha)
  have hc : view c = _ := set_prefix b (congrArg (fun p => p.2.2.2) hb)
  have hd : view d = _ := store_tag c (congrArg (fun p => p.2.2.2) hc)
  simp only [view, Prod.mk.injEq] at ha hb hc hd
  change a.rip = _ ∧ b.rip = _ ∧ c.rip = _ ∧ c.regs.get .rbp = _
  simp (config := {decide := true}) [hc.2.1, hb.2.1, ha.2.1, hc.1, hb.1, ha.1,
    Regs.get_set_ne, BitVec.add_assoc]

end Crypto.Secp256k1.ECDH.X86_64
