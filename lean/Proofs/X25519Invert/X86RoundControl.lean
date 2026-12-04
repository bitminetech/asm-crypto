import Proofs.X25519Invert.X86Products
import Proofs.X25519Invert.X86TableLoaded

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted localAccesses move move_effect)

def tableCode : List Instr := tablePrefix ++ [shiftByCL, testLowBit, skipZero]
def latchCode : List Instr := [decrement, continueRound]

theorem round_control_decodes : checkFragment 0x71 tableCode = true ∧ checkFragment 0x9f latchCode = true := by
  decide +kernel

theorem table_prepare (s : Cpu) (i : Fin 255) (live : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val) :
    let out := execute (tablePrefix.take 3) s
    out.regs.get .rdx + out.regs.get .rax * 8#64 = tableAddress s i.val := by
  let moved := step (move .rax .r12) s
  let shifted := step selectLimb moved
  have movedEffect := move_effect s .rax .r12 live
  have movedLive : moved.ms = none := (congrArg Cpu.ms movedEffect).trans live
  obtain ⟨rax, pc, _, _, ready⟩ := select_limb_effect moved movedLive
  have word : shifted.regs.get .rax = BitVec.ofNat 64 (i.val / 64) := by
    have same : moved.regs.get .rax = BitVec.ofNat 64 i.val := by
      change (step (move .rax .r12) s).regs.get .rax = _
      rw [movedEffect, Regs.get_set_same, index]
    rw [show shifted.regs.get .rax = _ from rax, same]
    have checked : ∀ j : Fin 255, BitVec.ofNat 64 j.val >>> 6 = BitVec.ofNat 64 (j.val / 64) := by decide +kernel
    exact checked i
  have offset : shifted.rip = s.rip + 7#64 := by
    rw [show shifted.rip = moved.rip + 4#64 from pc, show moved.rip = s.rip + 3#64 from congrArg Cpu.rip movedEffect,
      BitVec.add_assoc]
    rfl
  change (step tableBase shifted).regs.get .rdx + (step tableBase shifted).regs.get .rax * 8#64 = _
  rw [base_effect shifted ready, Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rax),
    offset, word, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]
  unfold tableAddress
  calc
    _ = s.rip + (7#64 + 7#64 + 1041#64) + BitVec.ofNat 64 (8 * (i.val / 64)) := by ac_rfl
    _ = _ := rfl

theorem table_data {authority : Authority} (s : Cpu) (i : Fin 255) (live : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (read : DataPermitted authority ⟨false, tableAddress s i.val, 8⟩) : DataGrants authority tableCode s := by
  let ready := execute (tablePrefix.take 3) s
  have splitCode : tableCode = tablePrefix.take 3 ++ [tableLoad, countMove, shiftByCL, testLowBit, skipZero] := rfl
  rw [splitCode, Crypto.Poly1305.X86_64.data_grants_append]
  refine ⟨⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩, ?_⟩
  refine ⟨⟨[⟨false, tableAddress s i.val, 8⟩], ?_, ?_⟩,
    ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · have address := table_prepare s i live index
    change localAccesses ready tableLoad = _
    simp [localAccesses, tableLoad, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, tableOperand, Ea.addr, Ea.offset, Scale.toVal, show ready.regs.get .rdx + ready.regs.get .rax * 8#64 = _ from address]
  · intro a mem p hit
    have matchA := List.mem_singleton.mp mem
    subst a
    exact read p hit

theorem table_control (s : Cpu) (i : Fin 255) (live : s.ms = none) (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (word : s.mem.readSize .q (tableAddress s i.val) = exponentWord (i.val / 64))
    (target : canonical (s.rip + 46#64) = true) :
    let out := execute tableCode s
    out.rip = (if exponent.testBit i.val then s.rip + 28#64 else s.rip + 46#64) ∧
      out.ms = none ∧ out.mem = s.mem := by
  let pre := execute tablePrefix s
  obtain ⟨pc, count, limb, mLive, mem⟩ := table_prefix s i live index
  have nextTarget : canonical (pre.rip + 25#64) = true := by
    rw [show pre.rip = _ from pc, BitVec.add_assoc]
    exact target
  obtain ⟨branch, done, same⟩ := exponent_branch pre i mLive count (limb.trans word) nextTarget
  rw [tableCode, Crypto.Poly1305.X86_64.execute_append]
  change (step skipZero (step testLowBit (step shiftByCL pre))).rip = _ ∧ _ ∧ _
  refine ⟨?_, done, same.trans mem⟩
  rw [branch, show pre.rip = _ from pc]
  split <;> simp only [BitVec.add_assoc] <;> rfl

end Crypto.X25519.Invert.X86_64
