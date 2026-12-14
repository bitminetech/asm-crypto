import Proofs.AES128CTR.ARM64ScheduleCopy

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add carry64_sub_ge)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Keccak256.ARM64 (decodeChunk)

def scheduleControl : List Arm64.Instr :=
  [.addSubImm .W64 .ADD .x21 .x21 1#12 false, .addSubImm .W64 .SUBS .xzr .x21 11#12 false, .bCond .CC (-44#64)]

theorem schedule_control_bound :
    ((expandInstructions.drop (0xd0 / 4)).take 3).mapM decodeChunk = some scheduleControl := by
  decide +kernel

theorem schedule_control_effect (s : Arm64.State) (i : Fin 11)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    let out := runDecoded scheduleControl s
    out.readReg64 .x21 = BitVec.ofNat 64 (i.val + 1) ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.pc = (if i.val = 10 then s.pc + 12#64 else s.pc - 36#64) := by
  have next : s.readReg64 .x21 + 1#64 = BitVec.ofNat 64 (i.val + 1) := by rw [index, BitVec.ofNat_add]
  change s.regs.regs 21#5 + 1#64 = _ at next
  have carry := carry64_sub_ge (BitVec.ofNat 64 (i.val + 1)) 11#64
  change (Arm64.AddWithCarry64 (BitVec.ofNat 64 (i.val + 1)) 18446744073709551604#64 true).2.c =
    decide (11 ≤ (BitVec.ofNat 64 (i.val + 1)).toNat) at carry
  have fits : i.val + 1 < 2 ^ 64 := by have := i.isLt; omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at carry
  by_cases last : i.val = 10
  · simp (config := {decide := true}) [scheduleControl, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.setPState,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.State.advancePC, Arm64.ConditionHolds, addWithCarry64_add, next, last, BitVec.add_assoc]
  · have short : ¬11 ≤ i.val + 1 := by have := i.isLt; omega
    simp (config := {decide := true}) [scheduleControl, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.setPState, Arm64.State.setPC,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.State.advancePC, Arm64.ConditionHolds, addWithCarry64_add, next, carry, last, short,
      BitVec.sub_eq_add_neg, BitVec.add_assoc]

def scheduleSlot (s : Arm64.State) (i : Nat) : BitVec 64 := s.readReg64 .x20 + (BitVec.ofNat 64 i <<< 6)
def rawKeySlot (s : Arm64.State) (i : Nat) : BitVec 64 := s.sp + (BitVec.ofNat 64 i <<< 4)

def rawRoundKey (s : Arm64.State) (i : Nat) : Words :=
  fun j => s.mem.read64 (rawKeySlot s i + BitVec.ofNat 64 (8 * (j.val % 2)))

def writeScheduleRound (s : Arm64.State) : Arm64.State := runDecoded scheduleControl (expandRound s)

def runScheduleRounds (s : Arm64.State) : Nat → Arm64.State
  | 0 => s
  | n + 1 => writeScheduleRound (runScheduleRounds s n)

theorem schedule_round_status (s : Arm64.State) : (writeScheduleRound s).readReg64 .x0 = 0#64 := by
  have retained (u : Arm64.State) : (runDecoded scheduleControl u).readReg64 .x0 = u.readReg64 .x0 := by
    simp (config := {decide := true}) [scheduleControl, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.State.setPC, Arm64.State.advancePC, Arm64.Reg.x0]
    split <;> rfl
  rw [writeScheduleRound, retained, expandRound, executeBitslice]
  exact bitslice_output_status_zero _

set_option maxRecDepth 4096 in
theorem write_schedule_round_effect (s : Arm64.State) (i : Fin 11)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val) (access : ExpandRoundAccess s) :
    let out := writeScheduleRound s
    subWordPlanes out (scheduleSlot s i.val) = bitslice (rawRoundKey s i.val) ∧
      out.readReg64 .x21 = BitVec.ofNat 64 (i.val + 1) ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = (if i.val = 10 then s.pc + 48#64 else s.pc) ∧
      (∀ p, 64 ≤ (p - scheduleSlot s i.val).toNat → out.mem.cells p = s.mem.cells p) := by
  let body := expandRound s
  obtain ⟨value, sp, live, pc, schedule, position, frame⟩ := expand_round_effect s access
  obtain ⟨count, base, mem, restored, running, returnPC⟩ := schedule_control_effect body i (position.trans index)
  have output : roundOutputAddress s = scheduleSlot s i.val := by rw [roundOutputAddress, index]; rfl
  have input : duplicatedKey s = rawRoundKey s i.val := by
    unfold duplicatedKey rawRoundKey roundBlockAddress rawKeySlot
    rw [index]
  refine ⟨?_, count, base.trans schedule, restored.trans sp, running.trans live, ?_, ?_⟩
  · change subWordPlanes (runDecoded scheduleControl body) (scheduleSlot s i.val) = _
    rw [← output]
    funext j
    change (runDecoded scheduleControl body).mem.read64 _ = _
    rw [mem]
    exact congrFun (value.trans (congrArg bitslice input)) j
  · change (runDecoded scheduleControl body).pc = _
    rw [returnPC, pc]
    by_cases last : i.val = 10 <;> simp [last, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · intro p apart
    change (runDecoded scheduleControl body).mem.cells p = _
    rw [mem]
    apply frame.outside
    rwa [output]

def ScheduleDisjoint (s : Arm64.State) : Prop :=
  (∀ (i j : Fin 11) (word byte : Fin 8), i ≠ j →
    64 ≤ ((scheduleSlot s i.val + BitVec.ofNat 64 (8 * word.val) + BitVec.ofNat 64 byte.val) -
      scheduleSlot s j.val).toNat) ∧
  (∀ (i j : Fin 11) (word : Fin 2) (byte : Fin 8),
    64 ≤ ((rawKeySlot s i.val + BitVec.ofNat 64 (8 * word.val) + BitVec.ofNat 64 byte.val) -
      scheduleSlot s j.val).toNat)

attribute [local irreducible] writeScheduleRound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem schedule_rounds_effect (s : Arm64.State) (n : Nat) (limit : n ≤ 11) (zero : s.readReg64 .x21 = 0#64)
    (access : ∀ i < n, ExpandRoundAccess (runScheduleRounds s i)) (disjoint : ScheduleDisjoint s) :
    let out := runScheduleRounds s n
    (∀ i : Fin 11, i.val < n → subWordPlanes out (scheduleSlot s i.val) = bitslice (rawRoundKey s i.val)) ∧
    (∀ p, (∀ i : Fin 11, i.val < n → 64 ≤ (p - scheduleSlot s i.val).toNat) → out.mem.cells p = s.mem.cells p) ∧
    out.readReg64 .x20 = s.readReg64 .x20 ∧ out.readReg64 .x21 = BitVec.ofNat 64 n ∧
    out.sp = s.sp ∧ out.status = s.status ∧ out.pc = (if n = 11 then s.pc + 48#64 else s.pc) := by
  induction n with
  | zero => exact ⟨fun i h => (Nat.not_lt_zero i.val h).elim, fun _ _ => rfl, rfl, zero, rfl, rfl, rfl⟩
  | succ n ih =>
    let i : Fin 11 := ⟨n, by omega⟩
    let prior := runScheduleRounds s n
    let out := writeScheduleRound prior
    obtain ⟨words, cells, schedule, position, sp, live, pc⟩ :=
      ih (by omega) (fun j hj => access j (by omega))
    obtain ⟨value, next, output, nextSP, nextLive, nextPC, frame⟩ :=
      write_schedule_round_effect prior i position (access n (by omega))
    have slot : scheduleSlot prior i.val = scheduleSlot s i.val := by unfold scheduleSlot; rw [schedule]
    have oldKey : rawRoundKey prior i.val = rawRoundKey s i.val := by
      funext j
      have base : rawKeySlot prior i.val = rawKeySlot s i.val := by unfold rawKeySlot; rw [sp]
      change prior.mem.read64 (rawKeySlot prior i.val + BitVec.ofNat 64 (8 * (j.val % 2))) = _
      rw [base]
      apply read64_eq_of_cells
      intro byte
      apply cells
      intro k _
      exact disjoint.2 i k ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩ byte
    refine ⟨?_, ?_, output.trans schedule, next, nextSP.trans sp, nextLive.trans live, ?_⟩
    · intro j before
      change subWordPlanes out (scheduleSlot s j.val) = _
      by_cases isNew : j = i
      · subst j
        change subWordPlanes out (scheduleSlot prior i.val) = _ at value
        rw [slot, oldKey] at value
        exact value
      · have earlier : j.val < n := by
          have neq : j.val ≠ n := fun equal => isNew (Fin.ext equal)
          omega
        have same : subWordPlanes out (scheduleSlot s j.val) = subWordPlanes prior (scheduleSlot s j.val) := by
          funext lane
          apply read64_eq_of_cells
          intro byte
          apply frame
          rw [slot]
          exact disjoint.1 j i lane byte isNew
        exact same.trans (words j earlier)
    · intro p outside
      have latest : 64 ≤ (p - scheduleSlot prior i.val).toNat := by rw [slot]; exact outside i (Nat.lt_succ_self n)
      exact (frame p latest).trans (cells p fun j hj => outside j (by omega))
    · change out.pc = _
      rw [show out.pc = _ from nextPC, pc, if_neg (by omega : n ≠ 11)]
      change (if n = 10 then s.pc + 48#64 else s.pc) = _
      by_cases last : n = 10
      · subst n; rfl
      · simp [last, show n + 1 ≠ 11 by omega]

theorem read64_pair (m : Arm64.Memory) (p : BitVec 64) :
    m.read64 p = m.read32 (p + 4#64) ++ m.read32 p := by
  simp only [Arm64.Memory.read64, Arm64.Memory.read32, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  generalize m.read8 (p + 7#64) = a, m.read8 (p + 6#64) = b,
    m.read8 (p + 5#64) = c, m.read8 (p + 4#64) = d
  generalize m.read8 (p + 3#64) = e, m.read8 (p + 2#64) = f, m.read8 (p + 1#64) = g, m.read8 p = h
  calc
    a ++ b ++ c ++ d ++ e ++ f ++ g ++ h = (a ++ b ++ c ++ d ++ e ++ f) ++ (g ++ h) := BitVec.append_assoc
    _ = (a ++ b ++ c ++ d ++ e) ++ (f ++ (g ++ h)) := BitVec.append_assoc
    _ = (a ++ b ++ c ++ d) ++ (e ++ (f ++ (g ++ h))) := BitVec.append_assoc
    _ = (a ++ b ++ c ++ d) ++ (e ++ f ++ (g ++ h)) := congrArg ((a ++ b ++ c ++ d) ++ ·) BitVec.append_assoc'
    _ = _ := congrArg ((a ++ b ++ c ++ d) ++ ·) BitVec.append_assoc'

theorem raw_round_words (s : Arm64.State) (key : Crypto.Reference.AES128Key)
    (raw : ∀ i : Fin 44, s.mem.read32 (s.sp + BitVec.ofNat 64 (4 * i.val)) = (expandWords key).getD i.val 0)
    (i : Fin 11) : rawRoundKey s i.val = roundWords (expandWords key) i := by
  funext lane
  let first := 4 * i.val + 2 * (lane.val % 2)
  have limit : first + 1 < 44 := by have := i.isLt; dsimp [first]; omega
  have lowAddress : rawKeySlot s i.val + BitVec.ofNat 64 (8 * (lane.val % 2)) =
      s.sp + BitVec.ofNat 64 (4 * first) := by
    unfold rawKeySlot
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    change (s.sp + BitVec.ofNat 64 i.val * BitVec.ofNat 64 16) + _ = _
    rw [← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    unfold first
    omega
  have highAddress : s.sp + BitVec.ofNat 64 (4 * first) + 4#64 =
      s.sp + BitVec.ofNat 64 (4 * (first + 1)) := by
    rw [BitVec.add_assoc, show 4#64 = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]
  change s.mem.read64 _ = (expandWords key).getD (first + 1) 0 ++ (expandWords key).getD first 0
  rw [lowAddress, read64_pair, highAddress]
  exact congrArg₂ (· ++ ·) (raw ⟨first + 1, limit⟩) (raw ⟨first, by omega⟩)

theorem schedule_rounds_ref (s : Arm64.State) (key : Crypto.Reference.AES128Key) (zero : s.readReg64 .x21 = 0#64)
    (access : ∀ i < 11, ExpandRoundAccess (runScheduleRounds s i)) (disjoint : ScheduleDisjoint s)
    (raw : ∀ i : Fin 44, s.mem.read32 (s.sp + BitVec.ofNat 64 (4 * i.val)) = (expandWords key).getD i.val 0)
    (r : Fin 11) (block : Fin 4) :
    blockInPlanes (subWordPlanes (runScheduleRounds s 11) (scheduleSlot s r.val)) block =
      EthLib.Cryptography.Aes.roundKey (Nr := 10) (Crypto.Reference.aes128Expand key) r.val (by omega) := by
  rw [(schedule_rounds_effect s 11 (by decide) zero access disjoint).1 r r.isLt, raw_round_words s key raw r]
  exact schedulePlanes_block key r block

end Crypto.AES128CTR.ARM64
