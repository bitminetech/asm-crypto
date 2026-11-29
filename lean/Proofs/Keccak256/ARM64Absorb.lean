import Proofs.Keccak256.ARM64Permutation
import Proofs.Keccak256.BlockWords
import Proofs.ARM64.ImportedArithmetic

namespace Crypto.Keccak256.ARM64

open Crypto.ARM64.Imported
open EthLib.Cryptography.Hash.Keccak

def absorbSetup : Arm64.Instr := .moveWide .W64 .MOVZ .x9 0#16 0

def absorbBody : List Arm64.Instr :=
  [.ldr .W64 .X64 false .x10 (.RegOffset .x2 .x9 .UXTX 0),
   .ldr .W64 .X64 false .x11 (.RegOffset .sp .x9 .UXTX 0),
   .logicalShift .W64 .EOR .x11 .x11 .x10 .LSL 0,
   .str .X64 .x11 (.RegOffset .sp .x9 .UXTX 0)]

def absorbLatch : List Arm64.Instr :=
  [.addSubImm .W64 .ADD .x9 .x9 8#12 false,
   .addSubImm .W64 .SUBS .xzr .x9 136#12 false,
   .bCond .CC 0xffffffffffffffe8#64]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem absorb_decoded : [0xb8, 0xbc, 0xc0, 0xc4, 0xc8, 0xcc, 0xd0, 0xd4].map decodeAt =
    ([absorbSetup] ++ absorbBody ++ absorbLatch).map some := by decide +kernel

private theorem runRoundCode_append (a b : List Arm64.Instr) (cpu : Arm64.State) :
    runRoundCode (a ++ b) cpu = runRoundCode b (runRoundCode a cpu) := by
  simp only [runRoundCode, List.foldl_append]

def absorbAddress (cpu : Arm64.State) : Address := cpu.sp + cpu.readReg64 .x9
def absorbInput (cpu : Arm64.State) : Address := cpu.readReg64 .x2 + cpu.readReg64 .x9

private theorem absorb_body_effect (cpu : Arm64.State) (aligned : cpu.spAligned = true)
    (inputRead : cpu.mem.canRead (absorbInput cpu) 8 = true)
    (stateRead : cpu.mem.canRead (absorbAddress cpu) 8 = true)
    (stateWrite : cpu.mem.canWrite (absorbAddress cpu) 8 = true) :
    let input := cpu.mem.read64 (absorbInput cpu)
    let mixed := cpu.mem.read64 (absorbAddress cpu) ^^^ input
    runRoundCode absorbBody cpu =
      (((cpu.writeReg64 .x10 input).writeReg64 .x11 mixed).setMem
        (cpu.mem.write64 (absorbAddress cpu) mixed)).setPC (cpu.pc + 16#64) := by
  simp only [absorbInput, Arm64.Reg.x2, Arm64.Reg.x9] at inputRead
  simp only [absorbAddress, Arm64.Reg.x9] at stateRead stateWrite
  simp (config := { decide := true }) [runRoundCode, absorbBody, absorbAddress, absorbInput,
    Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execStr, Arm64.execLogicalShift, Arm64.evalLogical,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, aligned,
    Arm64.evalAddrMode, Arm64.extendVal, Arm64.shiftVal, Arm64.shift64, Arm64.Memory.readSized,
    Arm64.Memory.writeSized, Arm64.State.readReg, Arm64.State.writeReg, inputRead, stateRead, stateWrite,
    Arm64.Reg.x2, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, BitVec.add_assoc]
  cases cpu
  simp (config := { decide := true }) [Arm64.State.writeReg64, Arm64.RegFile.write,
    Arm64.State.setMem, Arm64.State.advancePC, Arm64.State.setPC, BitVec.add_assoc]
  funext i
  by_cases atTemp : i = 11#5 <;> simp [atTemp]

private theorem setPC_twice (cpu : Arm64.State) (p q : Address) :
    (cpu.setPC p).setPC q = cpu.setPC q := by cases cpu; rfl

private theorem setPC_write (cpu : Arm64.State) (p : Address) (r : Arm64.Reg) (v : Address) :
    (cpu.setPC p).writeReg64 r v = (cpu.writeReg64 r v).setPC p := by cases cpu; cases r <;> rfl

private theorem setPC_flags (cpu : Arm64.State) (p : Address) (flags : Arm64.PState) :
    (cpu.setPC p).setPState flags = (cpu.setPState flags).setPC p := by cases cpu; rfl

@[simp] private theorem reg_after_pc (cpu : Arm64.State) (p : Address) (r : Arm64.Reg) :
    (cpu.setPC p).readReg64 r = cpu.readReg64 r := by cases cpu; cases r <;> rfl

@[simp] private theorem reg_after_flags (cpu : Arm64.State) (flags : Arm64.PState) (r : Arm64.Reg) :
    (cpu.setPState flags).readReg64 r = cpu.readReg64 r := by cases cpu; cases r <;> rfl

private theorem absorb_latch_effect (cpu : Arm64.State) :
    let offset := cpu.readReg64 .x9 + 8#64
    let flags := (Arm64.AddWithCarry64 offset (~~~136#64) true).2
    runRoundCode absorbLatch cpu =
      ((cpu.writeReg64 .x9 offset).setPState flags).setPC
        (if offset.toNat < 136 then cpu.pc + 0xfffffffffffffff0#64 else cpu.pc + 12#64) := by
  have carry (x : Address) :
      (Arm64.AddWithCarry64 x 0xffffffffffffff77#64 true).2.c = decide (136 ≤ x.toNat) :=
    carry64_sub_ge x 136#64
  simp (config := { decide := true }) [runRoundCode, absorbLatch, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.ConditionHolds, Arm64.State.readReg, Arm64.State.writeReg,
    addWithCarry64_add, carry, Arm64.Reg.x9, BitVec.add_assoc]
  split
  all_goals
    rename_i outcome
    cases cpu
    simp [outcome, Arm64.State.writeReg64, Arm64.RegFile.write,
      Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setPState, BitVec.add_assoc]

def absorbCycle : List Arm64.Instr := absorbBody ++ absorbLatch

structure CycleEntry (base : Address) (cpu : Arm64.State) (n : Nat) : Prop where
  pc : cpu.pc = base + (if n < 17 then 0xbc else 0xd8)
  index : cpu.readReg64 .x9 = BitVec.ofNat 64 (8 * n)
  access : RoundAccess cpu

private theorem absorb_cycle_effect (base : Address) (cpu : Arm64.State) (n : Nat) (inside : n < 17)
    (entry : CycleEntry base cpu n)
    (read : cpu.mem.canRead (wordAddress (cpu.readReg64 .x2) n) 8 = true) :
    let offset := BitVec.ofNat 64 (8 * (n + 1))
    let input := cpu.mem.read64 (wordAddress (cpu.readReg64 .x2) n)
    let mixed := cpu.mem.read64 (wordAddress cpu.sp n) ^^^ input
    let memory := cpu.mem.write64 (wordAddress cpu.sp n) mixed
    let flags := (Arm64.AddWithCarry64 offset (~~~136#64) true).2
    runRoundCode absorbCycle cpu =
      (((((cpu.writeReg64 .x10 input).writeReg64 .x11 mixed).setMem memory).writeReg64 .x9 offset).setPState
        flags).setPC (base + (if n + 1 < 17 then 0xbc else 0xd8)) := by
  let input := cpu.mem.read64 (wordAddress (cpu.readReg64 .x2) n)
  let mixed := cpu.mem.read64 (wordAddress cpu.sp n) ^^^ input
  let memory := cpu.mem.write64 (wordAddress cpu.sp n) mixed
  let mid := (((cpu.writeReg64 .x10 input).writeReg64 .x11 mixed).setMem memory).setPC (cpu.pc + 16#64)
  have stack : absorbAddress cpu = wordAddress cpu.sp n := by
    simp only [absorbAddress, entry.index, wordAddress]
  have source : absorbInput cpu = wordAddress (cpu.readReg64 .x2) n := by
    simp only [absorbInput, entry.index, wordAddress]
  have head : runRoundCode absorbBody cpu = mid := by
    simpa only [stack, source, mid, input, mixed, memory] using
      absorb_body_effect cpu entry.access.aligned (by rw [source]; exact read)
        (by rw [stack]; exact entry.access.readable n (by omega))
        (by rw [stack]; exact entry.access.writable n (by omega))
  have middleIndex : mid.readReg64 .x9 = BitVec.ofNat 64 (8 * n) := by
    simp (config := { decide := true }) [mid, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, entry.index]
  have increment : mid.readReg64 .x9 + 8#64 = BitVec.ofNat 64 (8 * (n + 1)) := by
    rw [middleIndex, Nat.mul_succ, BitVec.ofNat_add]
  have small : (BitVec.ofNat 64 (8 * (n + 1))).toNat < 136 ↔ n + 1 < 17 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * (n + 1) < 2^64)]
    omega
  simp only [absorbCycle, runRoundCode_append, head, absorb_latch_effect, increment]
  have atLoop := entry.pc
  rw [if_pos inside] at atLoop
  have midPc : mid.pc = base + 0xcc#64 := by
    change cpu.pc + 16#64 = _
    rw [atLoop, BitVec.add_assoc]
    rfl
  have again : mid.pc + 0xfffffffffffffff0#64 = base + 0xbc#64 := by
    rw [midPc, BitVec.add_assoc]
    rfl
  have past : mid.pc + 12#64 = base + 0xd8#64 := by
    rw [midPc, BitVec.add_assoc]
    rfl
  by_cases more : n + 1 < 17
  · rw [if_pos (small.mpr more), if_pos more, again]
    simp only [mid, setPC_write, setPC_flags, setPC_twice]
    rfl
  · rw [if_neg (fun short => more (small.mp short)), if_neg more, past]
    simp only [mid, setPC_write, setPC_flags, setPC_twice]
    rfl

def absorbPrefix : Nat → List Arm64.Instr
  | 0 => []
  | n + 1 => absorbPrefix n ++ absorbCycle

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem absorb_fragment : checkFragment 0xbc absorbCycle = true := by decide +kernel

structure Absorbed (base : Address) (cpu out : Arm64.State) (n : Nat) : Prop where
  next : CycleEntry base out n
  stack : out.sp = cpu.sp
  status : out.status = cpu.status
  regs : ∀ i, savedRegister i →
    out.readReg64 (.gpr (BitVec.ofNat 5 i)) = cpu.readReg64 (.gpr (BitVec.ofNat 5 i))
  lanes : ∀ i < 25, out.mem.read64 (wordAddress cpu.sp i) =
    cpu.mem.read64 (wordAddress cpu.sp i) ^^^
      (if i < n then cpu.mem.read64 (wordAddress (cpu.readReg64 .x2) i) else 0#64)
  outside : ∀ p, 8 * n ≤ (p - cpu.sp).toNat → out.mem.cells p = cpu.mem.cells p
  readable : ∀ p width, cpu.mem.canRead p width = true → out.mem.canRead p width = true
  path : AddressPath base cpu (absorbPrefix n)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem absorb_prefix (base : Address) (cpu : Arm64.State) (entry : CycleEntry base cpu 0)
    (input : ∀ i < 17, cpu.mem.canRead (wordAddress (cpu.readReg64 .x2) i) 8 = true)
    (apart : ∀ i < 17, ∀ k : Fin 8,
      136 ≤ (wordAddress (cpu.readReg64 .x2) i + BitVec.ofNat 64 k.val - cpu.sp).toNat)
    (n : Nat) (within : n ≤ 17) (running : cpu.status = .Running) :
    Absorbed base cpu (runRoundCode (absorbPrefix n) cpu) n := by
  induction n with
  | zero =>
    refine ⟨entry, rfl, rfl, fun _ _ => rfl, ?_, fun _ _ => rfl, fun _ _ granted => granted, .nil cpu⟩
    intro i _
    simp [absorbPrefix, runRoundCode]
  | succ n ih =>
    let mid := runRoundCode (absorbPrefix n) cpu
    have before : Absorbed base cpu mid n := ih (by omega)
    have fromInput : mid.readReg64 .x2 = cpu.readReg64 .x2 := before.regs 2 (by decide)
    have canRead : mid.mem.canRead (wordAddress (mid.readReg64 .x2) n) 8 = true := by
      rw [fromInput]
      exact before.readable _ _ (input n (by omega))
    have stored := absorb_cycle_effect base mid n (by omega) before.next canRead
    let destination := wordAddress cpu.sp n
    let source := wordAddress (cpu.readReg64 .x2) n
    have readSource : mid.mem.read64 source = cpu.mem.read64 source := by
      apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
      intro k
      exact before.outside _ (Nat.le_trans (by omega : 8 * n ≤ 136) (apart n (by omega) k))
    have readState : mid.mem.read64 destination = cpu.mem.read64 destination := by
      simpa [destination] using before.lanes n (by omega)
    let last := runRoundCode absorbCycle mid
    have memory : last.mem = mid.mem.write64 destination (cpu.mem.read64 destination ^^^ cpu.mem.read64 source) := by
      change (runRoundCode absorbCycle mid).mem = _
      rw [stored]
      change mid.mem.write64 (wordAddress mid.sp n)
        (mid.mem.read64 (wordAddress mid.sp n) ^^^ mid.mem.read64 (wordAddress (mid.readReg64 .x2) n)) = _
      rw [before.stack, fromInput, readSource, readState]
    have stack : last.sp = cpu.sp := by
      change (runRoundCode absorbCycle mid).sp = _
      rw [stored]
      exact before.stack
    have status : last.status = cpu.status := by
      change (runRoundCode absorbCycle mid).status = _
      rw [stored]
      exact before.status
    have readFrame (p : Address) (width : Nat) (granted : cpu.mem.canRead p width = true) :
        last.mem.canRead p width = true := by
      rw [memory]
      exact canRead_write64 _ _ _ _ _ (before.readable p width granted)
    have access : RoundAccess last := by
      refine ⟨?_, ?_, ?_⟩
      · rw [Arm64.State.spAligned, stack, ← before.stack]
        exact before.next.access.aligned
      · intro i fit
        rw [stack, ← before.stack, memory]
        exact canRead_write64 _ _ _ _ _ (before.next.access.readable i fit)
      · intro i fit
        rw [stack, ← before.stack, memory, canWrite_write64]
        exact before.next.access.writable i fit
    have path : AddressPath base cpu (absorbPrefix (n + 1)) := by
      rw [absorbPrefix]
      have atCycle : mid.pc = base + 0xbc#64 := by
        simpa only [if_pos (by omega : n < 17)] using before.next.pc
      exact before.path.append (fragment_path (checked_fragment absorb_fragment) atCycle (status.trans running))
    simp only [absorbPrefix, runRoundCode_append]
    change Absorbed base cpu last (n + 1)
    refine ⟨⟨?_, ?_, access⟩, stack, status, ?_, ?_, ?_, readFrame, path⟩
    · change (runRoundCode absorbCycle mid).pc = _
      rw [stored]
      rfl
    · change (runRoundCode absorbCycle mid).readReg64 .x9 = _
      rw [stored]
      simp [Arm64.Reg.x9]
    · intro i kept
      have bound : i < 31 := by unfold savedRegister at kept; omega
      have noTemporary (r : BitVec 5) (between : 9 ≤ r.toNat ∧ r.toNat ≤ 11) :
          BitVec.ofNat 5 i ≠ r := by
        intro eq
        have equality := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 32)] at equality
        unfold savedRegister at kept
        omega
      have noZero : BitVec.ofNat 5 i ≠ 31#5 := by
        intro eq
        have equality := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 32)] at equality
        change i = 31 at equality
        omega
      change (runRoundCode absorbCycle mid).readReg64 _ = _
      rw [stored]
      simp (config := { decide := true }) [Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, noZero,
        noTemporary 9#5 (by decide), noTemporary 10#5 (by decide), noTemporary 11#5 (by decide),
        before.regs i kept]
    · intro i fit
      rw [memory]
      rw [readWord_write_word _ _ _ (by omega : i < 50) (by omega : n < 50)]
      by_cases recent : i = n
      · subst i
        simp [destination, source]
      · rw [if_neg recent, before.lanes i fit]
        by_cases earlier : i < n
        · rw [if_pos earlier, if_pos (by omega : i < n + 1)]
        · rw [if_neg earlier, if_neg (by omega : ¬i < n + 1)]
    · intro p outside
      rw [memory]
      exact (write64_cells_outside _ _ _ _ (outside_word_of_distance (by omega : n < 2^61) outside)).trans
        (before.outside p (by omega))

theorem absorb_state (base : Address) (cpu out : Arm64.State)
    (effect : Absorbed base cpu out 17) (input : Nat → UInt64)
    (read : ∀ i < 17, cpu.mem.read64 (wordAddress (cpu.readReg64 .x2) i) = (input i).toBitVec) :
    lanes out = Internal.absorbBlock RATE_256 (lanes cpu) (fun atByte => input (atByte / 8)) 0 := by
  unfold lanes
  apply absorb_words
  intro i inside
  apply UInt64.toBitVec_inj.mp
  simp only [readWord, effect.stack, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_xor, effect.lanes i inside]
  by_cases used : i < 17
  · simp only [if_pos used, read i used, Nat.zero_add, show (8 * i) / 8 = i by omega]
  · simp [used]

end Crypto.Keccak256.ARM64
