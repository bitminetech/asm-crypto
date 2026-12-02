import Proofs.AES128CTR.ARM64Code
import Proofs.ARM64.ImportedArithmetic
import Proofs.HMACSHA256.ARM64Memory
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_canRead writeWords_canWrite writeWords_outside)
open Crypto.Keccak256.ARM64 (decodeChunk)

inductive RoundKeySite where
  | initial
  | round

def RoundKeySite.registers : RoundKeySite → Arm64.Reg × Arm64.Reg × Arm64.Reg × Arm64.Reg × Arm64.Reg
  | .initial => (.x20, .x19, .x9, .x10, .x11)
  | .round => (.x0, .x1, .x10, .x11, .x12)

def roundKeyBody (site : RoundKeySite) : List Arm64.Instr :=
  let (state, key, offset, a, b) := site.registers
  let read (ptr : Arm64.Reg) : Arm64.AddrMode := .RegOffset ptr offset .UXTX 0
  [.ldr .W64 .X64 false a (read state), .ldr .W64 .X64 false b (read key),
   .logicalShift .W64 .EOR a a b .LSL 0, .str .X64 a (read state)]

def roundKeyControl (site : RoundKeySite) : List Arm64.Instr :=
  let (_, _, offset, _, _) := site.registers
  [.addSubImm .W64 .ADD offset offset 8#12 false, .addSubImm .W64 .SUBS .xzr offset 64#12 false,
   .bCond .CC (-24#64)]

set_option maxRecDepth 4096 in
theorem round_key_bound :
    ((encrypt4Instructions.drop (0x34 / 4)).take 7).mapM decodeChunk =
      some (roundKeyBody .initial ++ roundKeyControl .initial) ∧
    ((mixInstructions.drop (0x12c / 4)).take 7).mapM decodeChunk =
      some (roundKeyBody .round ++ roundKeyControl .round) := by
  decide +kernel

def stateAddress (site : RoundKeySite) (s : Arm64.State) : BitVec 64 :=
  let (state, _, offset, _, _) := site.registers
  s.readReg64 state + s.readReg64 offset

def roundKeyAddress (site : RoundKeySite) (s : Arm64.State) : BitVec 64 :=
  let (_, key, offset, _, _) := site.registers
  s.readReg64 key + s.readReg64 offset

def roundKeyOffset (site : RoundKeySite) (s : Arm64.State) : BitVec 64 :=
  let (_, _, offset, _, _) := site.registers
  s.readReg64 offset

def roundKeyStateBase (site : RoundKeySite) (s : Arm64.State) : BitVec 64 := s.readReg64 site.registers.1
def roundKeyBase (site : RoundKeySite) (s : Arm64.State) : BitVec 64 := s.readReg64 site.registers.2.1

theorem round_key_state_address (site : RoundKeySite) (s : Arm64.State) :
    stateAddress site s = roundKeyStateBase site s + roundKeyOffset site s := by
  cases site <;> rfl

theorem round_key_address (site : RoundKeySite) (s : Arm64.State) :
    roundKeyAddress site s = roundKeyBase site s + roundKeyOffset site s := by
  cases site <;> rfl

set_option maxRecDepth 4096 in
theorem round_key_body_effect (site : RoundKeySite) (s : Arm64.State)
    (state : s.mem.canRead (stateAddress site s) 8 = true)
    (key : s.mem.canRead (roundKeyAddress site s) 8 = true)
    (write : s.mem.canWrite (stateAddress site s) 8 = true) :
    let out := runDecoded (roundKeyBody site) s
    let dest := stateAddress site s
    out.mem = s.mem.write64 dest (s.mem.read64 dest ^^^ s.mem.read64 (roundKeyAddress site s)) ∧
      stateAddress site out = dest ∧ roundKeyAddress site out = roundKeyAddress site s ∧
      roundKeyOffset site out = roundKeyOffset site s ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 16#64 ∧
      out.readReg64 .lr = s.readReg64 .lr := by
  cases site <;>
    simp [stateAddress, roundKeyAddress, RoundKeySite.registers, Arm64.Reg.x0, Arm64.Reg.x1,
      Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x19, Arm64.Reg.x20] at state key write
  all_goals
    simp (config := {decide := true}) [stateAddress, roundKeyAddress, roundKeyOffset, roundKeyBody,
      RoundKeySite.registers, runDecoded, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execStr,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.extendVal, Arm64.State.readReg, Arm64.State.writeReg, Arm64.Memory.readSized,
      Arm64.Memory.writeSized, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12,
      Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.lr, state, key, write, BitVec.add_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem round_key_control_effect (site : RoundKeySite) (s : Arm64.State) (i : Fin 8)
    (index : roundKeyOffset site s = BitVec.ofNat 64 (8 * i.val)) :
    let out := runDecoded (roundKeyControl site) s
    roundKeyOffset site out = BitVec.ofNat 64 (8 * (i.val + 1)) ∧
      out.pc = (if i.val = 7 then s.pc + 12#64 else s.pc - 16#64) ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧
      roundKeyStateBase site out = roundKeyStateBase site s ∧ roundKeyBase site out = roundKeyBase site s ∧
      out.readReg64 .lr = s.readReg64 .lr := by
  cases site <;> fin_cases i <;>
    simp [roundKeyOffset, RoundKeySite.registers, Arm64.Reg.x9, Arm64.Reg.x10,
      Arm64.State.readReg64, Arm64.RegFile.read] at index
  all_goals
    simp (config := {decide := true}) [roundKeyControl, roundKeyOffset, roundKeyStateBase, roundKeyBase, RoundKeySite.registers,
      runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
      Arm64.State.writeReg, Arm64.State.setPState, Arm64.ConditionHolds, addWithCarry64_add,
      Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x19, Arm64.Reg.x20,
      index, BitVec.sub_eq_add_neg, BitVec.add_assoc]

def runRoundKeyStep (site : RoundKeySite) (s : Arm64.State) : Arm64.State :=
  runDecoded (roundKeyControl site) (runDecoded (roundKeyBody site) s)

set_option maxRecDepth 4096 in
theorem round_key_step_effect (site : RoundKeySite) (s : Arm64.State) (i : Fin 8)
    (index : roundKeyOffset site s = BitVec.ofNat 64 (8 * i.val))
    (state : s.mem.canRead (stateAddress site s) 8 = true)
    (key : s.mem.canRead (roundKeyAddress site s) 8 = true)
    (write : s.mem.canWrite (stateAddress site s) 8 = true) :
    let out := runRoundKeyStep site s
    let dest := stateAddress site s
    out.mem = s.mem.write64 dest (s.mem.read64 dest ^^^ s.mem.read64 (roundKeyAddress site s)) ∧
      roundKeyOffset site out = BitVec.ofNat 64 (8 * (i.val + 1)) ∧
      roundKeyStateBase site out = roundKeyStateBase site s ∧ roundKeyBase site out = roundKeyBase site s ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.readReg64 .lr = s.readReg64 .lr ∧
      out.pc = (if i.val = 7 then s.pc + 28#64 else s.pc) := by
  let body := runDecoded (roundKeyBody site) s
  obtain ⟨mem, state, key, offset, sp, status, pc, lr⟩ := round_key_body_effect site s state key write
  obtain ⟨next, branch, sameMem, sameSP, sameStatus, destBase, keyBase, sameLR⟩ :=
    round_key_control_effect site body i (offset.trans index)
  rw [round_key_state_address, round_key_state_address, offset] at state
  rw [round_key_address, round_key_address, offset] at key
  refine ⟨sameMem.trans mem, next, destBase.trans ((BitVec.add_left_inj _).mp state),
    keyBase.trans ((BitVec.add_left_inj _).mp key), sameSP.trans sp, sameStatus.trans status, sameLR.trans lr, ?_⟩
  change (runDecoded (roundKeyControl site) body).pc = _
  rw [branch, pc]
  by_cases final : i.val = 7 <;> simp [final, BitVec.sub_eq_add_neg, BitVec.add_assoc]

structure RoundKeyAccess (site : RoundKeySite) (s : Arm64.State) : Prop where
  stateRead : ∀ i : Fin 8, s.mem.canRead (roundKeyStateBase site s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  keyRead : ∀ i : Fin 8, s.mem.canRead (roundKeyBase site s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  stateWrite : ∀ i : Fin 8, s.mem.canWrite (roundKeyStateBase site s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  keyOutside : ∀ (i j : Fin 8), 64 ≤ ((roundKeyBase site s + BitVec.ofNat 64 (8 * i.val) +
    BitVec.ofNat 64 j.val) - roundKeyStateBase site s).toNat

def applyRoundKey (site : RoundKeySite) (s : Arm64.State) : Nat → Arm64.State
  | 0 => s
  | n + 1 => runRoundKeyStep site (applyRoundKey site s n)

def roundKeyWord (site : RoundKeySite) (s : Arm64.State) (i : Nat) : BitVec 64 :=
  let displacement := BitVec.ofNat 64 (8 * i)
  s.mem.read64 (roundKeyStateBase site s + displacement) ^^^ s.mem.read64 (roundKeyBase site s + displacement)

attribute [local irreducible] runRoundKeyStep

set_option maxRecDepth 4096 in
theorem apply_round_key_effect (site : RoundKeySite) (s : Arm64.State) (n : Nat) (bound : n ≤ 8)
    (zero : roundKeyOffset site s = 0#64) (access : RoundKeyAccess site s) :
    let out := applyRoundKey site s n
    out.mem = writeWords s.mem (roundKeyStateBase site s) (roundKeyWord site s) n ∧
      roundKeyOffset site out = BitVec.ofNat 64 (8 * n) ∧
      roundKeyStateBase site out = roundKeyStateBase site s ∧ roundKeyBase site out = roundKeyBase site s ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.readReg64 .lr = s.readReg64 .lr ∧
      out.pc = (if n = 8 then s.pc + 28#64 else s.pc) := by
  induction n with
  | zero => exact ⟨rfl, zero, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    let i : Fin 8 := ⟨n, by omega⟩
    let prior := applyRoundKey site s n
    obtain ⟨mem, offset, base, keyBase, sp, status, lr, pc⟩ := ih (by omega)
    have dest : stateAddress site prior = roundKeyStateBase site s + BitVec.ofNat 64 (8 * n) := by
      rw [round_key_state_address, base, offset]
    have src : roundKeyAddress site prior = roundKeyBase site s + BitVec.ofNat 64 (8 * n) := by
      rw [round_key_address, keyBase, offset]
    have stateRead : prior.mem.canRead (stateAddress site prior) 8 = true := by
      rw [mem, dest]
      exact writeWords_canRead _ _ _ _ _ _ (access.stateRead i)
    have keyRead : prior.mem.canRead (roundKeyAddress site prior) 8 = true := by
      rw [mem, src]
      exact writeWords_canRead _ _ _ _ _ _ (access.keyRead i)
    have stateWrite : prior.mem.canWrite (stateAddress site prior) 8 = true := by
      rw [mem, dest, writeWords_canWrite]
      exact access.stateWrite i
    have stateValue : prior.mem.read64 (stateAddress site prior) = s.mem.read64 (stateAddress site prior) := by
      rw [mem, dest]
      apply read64_eq_of_cells
      intro j
      apply writeWords_outside
      rw [BitVec.add_assoc, BitVec.add_comm (roundKeyStateBase site s), BitVec.add_sub_cancel,
        ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
      omega
    have keyValue : prior.mem.read64 (roundKeyAddress site prior) = s.mem.read64 (roundKeyAddress site prior) := by
      rw [mem, src]
      apply read64_eq_of_cells
      intro j
      exact writeWords_outside _ _ _ _ _ (Nat.le_trans (by omega : 8 * n ≤ 64) (access.keyOutside i j))
    obtain ⟨output, next, stateBase, roundBase, outSP, outStatus, outLR, outPC⟩ :=
      round_key_step_effect site prior i offset stateRead keyRead stateWrite
    refine ⟨?_, next, stateBase.trans base, roundBase.trans keyBase, outSP.trans sp, outStatus.trans status,
      outLR.trans lr, ?_⟩
    · change (runRoundKeyStep site prior).mem = _
      rw [output, stateValue, keyValue, mem, dest, src, writeWords]
      rfl
    · change (runRoundKeyStep site prior).pc = _
      rw [outPC, pc, if_neg (by omega : n ≠ 8)]
      change (if n = 7 then s.pc + 28#64 else s.pc) = _
      by_cases h : n = 7
      · subst n
        rfl
      · simp [h, show n + 1 ≠ 8 by omega]

end Crypto.AES128CTR.ARM64
