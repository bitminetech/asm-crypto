import Proofs.Ed25519PointMul.X86Code
import Proofs.Ed25519PublicKey.ScalarSchedule

namespace Crypto.Ed25519.PointMul.X86_64

open X86
open Crypto.Ed25519.PublicKey (xorMaskSelect)
open Crypto.Poly1305.X86_64 (step_mov)

def selectedAddress (s : Cpu) := s.regs.get .rsp + s.regs.get .rcx
def alternativeAddress (s : Cpu) := s.regs.get .rsp + s.regs.get .rcx + 128#64
def selectWordBody := mulSelectWord.take 7
def selectWordTest := mulSelectWord[7]!
def selectWordJump := mulSelectWord[8]!
def selectWordStored (s : Cpu) := run selectWordBody s

structure SelectStore (s out : Cpu) (pick : Bool) : Prop where
  mem : out.mem = s.mem.writeSize .q (selectedAddress s)
    (s.mem.readSize .q (if pick then alternativeAddress s else selectedAddress s))
  cursor : out.regs.get .rcx = s.regs.get .rcx + 8#64
  stack : out.regs.get .rsp = s.regs.get .rsp
  index : out.regs.get .r12 = s.regs.get .r12
  mask : out.regs.get .rdx = s.regs.get .rdx
  pc : out.rip = s.rip + 28#64
  live : out.ms = none
  preserves : ∀ r : GPR, r ≠ .rax → r ≠ .rsi → r ≠ .rcx → out.regs.get r = s.regs.get r

@[local simp] private theorem fullMask (w : Val) : w &&& Size.q.mask = w := BitVec.and_allOnes

private def selectWordLoads := mulSelectWord.take 2
private def selectWordMix := (mulSelectWord.drop 2).take 3
private def selectWordWrite := (mulSelectWord.drop 5).take 2

private theorem selectLoads_effect (s : Cpu) (live : s.ms = none) :
    run selectWordLoads s = {s with
      regs := (s.regs.set .rax (s.mem.readSize .q (selectedAddress s))).set .rsi
        (s.mem.readSize .q (alternativeAddress s))
      rip := s.rip + 12#64} := by
  simp (config := {decide := true}) [selectWordLoads, mulSelectWord, selectLeft, selectRight, run,
    step_mov, live, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Scale.toVal, Value.writeView,
    Regs.get_set_ne, BitVec.add_assoc, selectedAddress, alternativeAddress]

private structure SelectMixView (s out : Cpu) where
  regs : out.regs = (s.regs.set .rsi ((s.regs.get .rsi ^^^ s.regs.get .rax) &&& s.regs.get .rdx)).set .rax
    (s.regs.get .rax ^^^ ((s.regs.get .rsi ^^^ s.regs.get .rax) &&& s.regs.get .rdx))
  mem : out.mem = s.mem
  pc : out.rip = s.rip + 9#64
  live : out.ms = none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem selectMix_effect (s : Cpu) (live : s.ms = none) : SelectMixView s (run selectWordMix s) := by
  constructor <;>
    simp only [selectWordMix, mulSelectWord, List.drop, List.take, run, List.foldl_cons, List.foldl_nil] <;>
    simp (config := {decide := true}) [step_and_reg_reg, step_xor_reg_reg, Cpu.getReg,
      Value.writeView_q, Value.trunc_q, Live, live, Regs.get_set_ne, Regs.get_set_same, Regs.set_set_same,
      BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem selectWrite_effect (s : Cpu) (live : s.ms = none)
    (i : Fin 16) (cursor : s.regs.get .rcx = BitVec.ofNat 64 (8 * i.val)) :
    let out := run selectWordWrite s
    out.regs = s.regs.set .rcx (s.regs.get .rcx + 8#64) ∧
      out.mem = s.mem.writeSize .q (selectedAddress s) (s.regs.get .rax) ∧
      out.rip = s.rip + 7#64 ∧ out.ms = none := by
  let written := step ⟨.mov .q selectLeft (.reg .rax), 4⟩ s
  have store : written = {s with
      mem := s.mem.writeSize .q (selectedAddress s) (s.regs.get .rax)
      rip := s.rip + 4#64} := by
    unfold written selectLeft
    rw [step_mov_mem_reg .q _ _ live rfl]
    simp [selectedAddress, Cpu.getReg, Ea.addr, Ea.offset, Scale.toVal]
  change let out := step ⟨.bin .add .d (.reg .rcx) (.imm 8#64), 3⟩ written
    out.regs = _ ∧ out.mem = _ ∧ out.rip = _ ∧ out.ms = _
  rw [store]
  simp (config := {decide := true}) [step, Cpu.stopped, live, Cpu.getReg, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Value.trunc,
    Flags.addResult, BitVec.add_assoc, cursor, Size.mask]
  have small : ∀ k : Fin 16,
      ((BitVec.ofNat 64 (8 * k.val) &&& 0xffffffff#64) + 8#64) &&& 0xffffffff#64 =
        BitVec.ofNat 64 (8 * k.val) + 8#64 := by decide +kernel
  rw [BitVec.and_assoc, BitVec.and_self, small i]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem selectWord_stored (s : Cpu) (i : Fin 16) (pick : Bool) (live : s.ms = none)
    (mask : s.regs.get .rdx = if pick then -1#64 else 0#64)
    (cursor : s.regs.get .rcx = BitVec.ofNat 64 (8 * i.val)) :
    SelectStore s (selectWordStored s) pick := by
  let loaded := run selectWordLoads s
  let mixed := run selectWordMix loaded
  have a := selectLoads_effect s live
  have liveA : loaded.ms = none := (congrArg Cpu.ms a).trans live
  have b := selectMix_effect loaded liveA
  have cursorMid : mixed.regs.get .rcx = BitVec.ofNat 64 (8 * i.val) := by
    rw [b.regs, show loaded.regs = _ from congrArg Cpu.regs a]
    simpa (config := {decide := true}) [Regs.get_set_ne] using cursor
  obtain ⟨regs, memory, pc, finalLive⟩ := selectWrite_effect mixed b.live i cursorMid
  have target : selectedAddress mixed = selectedAddress s := by
    unfold selectedAddress
    rw [b.regs, show loaded.regs = _ from congrArg Cpu.regs a]
    simp (config := {decide := true}) [Regs.get_set_ne]
  have chosen : mixed.regs.get .rax = s.mem.readSize .q (if pick then alternativeAddress s else selectedAddress s) := by
    rw [b.regs, Regs.get_set_same, show loaded.regs = _ from congrArg Cpu.regs a]
    simp (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same]
    have which := xorMaskSelect (s.mem.readSize .q (selectedAddress s))
      (s.mem.readSize .q (alternativeAddress s)) (s.regs.get .rdx) pick mask
    rw [BitVec.xor_comm (s.mem.readSize .q (selectedAddress s)) (s.mem.readSize .q (alternativeAddress s))] at which
    exact which.trans (by cases pick <;> rfl)
  have split : selectWordStored s = run selectWordWrite mixed := by
    unfold selectWordStored mixed loaded
    rw [show selectWordBody = selectWordLoads ++ selectWordMix ++ selectWordWrite from rfl]
    simp only [run, List.foldl_append]
  rw [split]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, finalLive, ?_⟩
  · rw [memory, target, chosen, b.mem, show loaded.mem = _ from congrArg Cpu.mem a]
  · rw [regs, Regs.get_set_same, b.regs, show loaded.regs = _ from congrArg Cpu.regs a]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · rw [regs, b.regs, show loaded.regs = _ from congrArg Cpu.regs a]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · rw [regs, b.regs, show loaded.regs = _ from congrArg Cpu.regs a]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · rw [regs, b.regs, show loaded.regs = _ from congrArg Cpu.regs a]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · rw [pc, b.pc, show loaded.rip = _ from congrArg Cpu.rip a]
    simp only [BitVec.add_assoc]
    rfl

  · intro r ax si cx
    rw [regs, Regs.get_set_ne _ _ _ _ (Ne.symm cx), b.regs, Regs.get_set_ne _ _ _ _ (Ne.symm ax),
      Regs.get_set_ne _ _ _ _ (Ne.symm si), show loaded.regs = _ from congrArg Cpu.regs a,
      Regs.get_set_ne _ _ _ _ (Ne.symm si), Regs.get_set_ne _ _ _ _ (Ne.symm ax)]

private theorem selectWordTest_effect (s : Cpu) (live : s.ms = none) :
    step selectWordTest s = {s with
      flags := Flags.sub .d (s.getReg .d .rcx) 127#64 s.flags
      rip := s.rip + 3#64} := by
  simp (config := {decide := true}) [selectWordTest, mulSelectWord, step, Cpu.stopped, live, Cpu.readOperand,
    Cpu.getReg, Cpu.setRip, Cpu.setFlags, Value.trunc, Size.mask]

private theorem selectWord_branch_flag (i : Fin 16) (flags : Flags) :
    Cc.be.eval (Flags.sub .d ((BitVec.ofNat 64 (8 * i.val) + 8#64) &&& Size.d.mask) 127#64 flags) = decide (i.val + 1 < 16) := by
  have checked : ∀ j : Fin 16, Cc.be.eval (Flags.sub .d ((BitVec.ofNat 64 (8 * j.val) + 8#64) &&& Size.d.mask) 127#64 default) =
      decide (j.val + 1 < 16) := by decide +kernel
  exact checked i

structure SelectWordView (s out : Cpu) (pick : Bool) (i : Fin 16) : Prop where
  mem : out.mem = s.mem.writeSize .q (selectedAddress s)
    (s.mem.readSize .q (if pick then alternativeAddress s else selectedAddress s))
  cursor : out.regs.get .rcx = BitVec.ofNat 64 (8 * (i.val + 1))
  stack : out.regs.get .rsp = s.regs.get .rsp
  index : out.regs.get .r12 = s.regs.get .r12
  mask : out.regs.get .rdx = s.regs.get .rdx
  pc : out.rip = if i.val + 1 < 16 then s.rip else s.rip + 33#64
  live : out.ms = none
  preserves : ∀ r : GPR, r ≠ .rax → r ≠ .rsi → r ≠ .rcx → out.regs.get r = s.regs.get r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem selectWord_effect (s : Cpu) (i : Fin 16) (pick : Bool) (live : s.ms = none)
    (mask : s.regs.get .rdx = if pick then -1#64 else 0#64)
    (cursor : s.regs.get .rcx = BitVec.ofNat 64 (8 * i.val))
    (target : canonical s.rip = true) :
    SelectWordView s (run mulSelectWord s) pick i := by
  have stored := selectWord_stored s i pick live mask cursor
  let check := step selectWordTest (selectWordStored s)
  have tested := selectWordTest_effect (selectWordStored s) stored.live
  have checkLive : check.ms = none := (congrArg Cpu.ms tested).trans stored.live
  have checkPC : check.rip = s.rip + 31#64 := by
    rw [show check.rip = _ from congrArg Cpu.rip tested, stored.pc, BitVec.add_assoc]
    rfl
  have jumpTarget : check.rip + 2#64 + (-33#64) = s.rip := by
    rw [checkPC, BitVec.add_assoc, BitVec.add_assoc]
    exact BitVec.add_zero _
  have branch : Cc.be.eval check.flags = decide (i.val + 1 < 16) := by
    rw [show check.flags = _ from congrArg Cpu.flags tested]
    change Cc.be.eval (Flags.sub .d ((selectWordStored s).regs.get .rcx &&& Size.d.mask) 127#64 _) = _
    rw [stored.cursor, cursor]
    exact selectWord_branch_flag i _
  have code : run mulSelectWord s = step ⟨.jcc .be (-33#64), 2⟩ check := rfl
  rw [code, step_jcc _ _ checkLive (fun _ => by rwa [jumpTarget])]
  have increment : BitVec.ofNat 64 (8 * i.val) + 8#64 = BitVec.ofNat 64 (8 * (i.val + 1)) := by
    rw [Nat.mul_succ, BitVec.ofNat_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Cpu.setRip, tested, check] using stored.mem
  · simp only [check, tested, stored.cursor, cursor, increment]
  · simpa only [Cpu.setRip, check, tested] using stored.stack
  · simpa only [Cpu.setRip, check, tested] using stored.index
  · simpa only [Cpu.setRip, check, tested] using stored.mask
  · change (if Cc.be.eval check.flags then check.rip + 2#64 + (-33#64) else check.rip + 2#64) = _
    rw [branch, jumpTarget, checkPC, BitVec.add_assoc]
    by_cases h : i.val + 1 < 16 <;> simp [h]
  · simpa only [Cpu.setRip, check, tested] using stored.live

  · intro r ax si cx
    simpa only [Cpu.setRip, check, tested] using stored.preserves r ax si cx

end Crypto.Ed25519.PointMul.X86_64
