import Proofs.AES128CTR.ARM64Code
import Proofs.AES128CTR.Transpose
import Proofs.Poly1305.ARM64Replay

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded reg_advance reg_write_gpr)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage Replay fragment_replay)

def wordRegister (i : Fin 8) : BitVec 5 := BitVec.ofNat 5 (2 + i.val)

def bitSwapCode (word mask : BitVec 5) (distance : Nat) : List Arm64.Instr :=
  [ .logicalShift .W64 .EOR .x10 (.gpr word) (.gpr word) .LSR distance
  , .logicalShift .W64 .AND .x10 .x10 (.gpr mask) .LSL 0
  , .logicalShift .W64 .EOR (.gpr word) (.gpr word) .x10 .LSL 0
  , .logicalShift .W64 .EOR (.gpr word) (.gpr word) .x10 .LSL distance
  ]

def transposeWordCode (i : Fin 8) : List Arm64.Instr :=
  bitSwapCode (wordRegister i) 11 7 ++ bitSwapCode (wordRegister i) 12 14 ++
    bitSwapCode (wordRegister i) 13 28

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem transpose_word_bound (i : Fin 8) :
    checkStraightLine (routineImage bitsliceInstructions) (0xe0 + 48 * i.val) (transposeWordCode i) =
      true := by
  fin_cases i <;> decide +kernel

private theorem eor_lsr (s : Arm64.State) (d a b : Arm64.Reg) (distance : Nat) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.logicalShift .W64 .EOR d a b .LSR distance) s =
      (s.writeReg64 d (s.readReg64 a ^^^ (s.readReg64 b >>> (distance % 64)))).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64]

private theorem eor_lsl (s : Arm64.State) (d a b : Arm64.Reg) (distance : Nat) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.logicalShift .W64 .EOR d a b .LSL distance) s =
      (s.writeReg64 d (s.readReg64 a ^^^ (s.readReg64 b <<< (distance % 64)))).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64]

private theorem and_reg (s : Arm64.State) (d a b : Arm64.Reg) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.logicalShift .W64 .AND d a b .LSL 0) s =
      (s.writeReg64 d (s.readReg64 a &&& s.readReg64 b)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64]

set_option maxRecDepth 1024 in
theorem bit_swap_effect (s : Arm64.State) (word mask : BitVec 5) (distance : Nat)
    (general : word ≠ 31#5) (wordScratch : word ≠ 10#5) (maskScratch : mask ≠ 10#5)
    (maskGeneral : mask ≠ 31#5) (short : distance < 64) :
    let out := runDecoded (bitSwapCode word mask distance) s
    out.readReg64 (.gpr word) =
      swapWithin (s.readReg64 (.gpr word)) (s.readReg64 (.gpr mask)) distance ∧
    (∀ r : BitVec 5, r ≠ 10#5 → r ≠ word → out.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
    out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧ out.pc = s.pc + 16#64 := by
  have scratchWord := Ne.symm wordScratch
  simp only [bitSwapCode, runDecoded, Arm64.Reg.x10, eor_lsr, and_reg, eor_lsl,
    reg_advance]
  constructor
  · simp only [swapWithin, reg_advance, reg_write_gpr, general, wordScratch, maskScratch,
      scratchWord, maskGeneral, eq_self, if_true, if_false, Nat.zero_mod,
      BitVec.shiftLeft_zero, show (10#5 : BitVec 5) ≠ 31#5 by decide, Nat.mod_eq_of_lt short]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r scratch different
      by_cases zero : r = 31#5
      · subst r
        rfl
      · simp only [reg_advance, reg_write_gpr, scratch, different, zero, general,
          show (10#5 : BitVec 5) ≠ 31#5 by decide, if_false]
    · rfl
    · rfl
    · rfl
    · simp [Arm64.State.advancePC, Arm64.State.writeReg64, BitVec.add_assoc]

private theorem run_append (front back : List Arm64.Instr) (s : Arm64.State) :
    runDecoded (front ++ back) s = runDecoded back (runDecoded front s) := by
  induction front generalizing s with
  | nil => rfl
  | cons op rest ih => exact ih (Arm64.execInstWithSvc Arm64.noSyscalls op s)

private theorem wordRegister_value (i : Fin 8) : (wordRegister i).toNat = 2 + i.val := by
  unfold wordRegister
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := i.isLt
  omega

set_option maxRecDepth 8192 in
theorem transpose_word_effect (s : Arm64.State) (i : Fin 8)
    (mask7 : s.readReg64 .x11 = 0x00AA00AA00AA00AA#64)
    (mask14 : s.readReg64 .x12 = 0x0000CCCC0000CCCC#64)
    (mask28 : s.readReg64 .x13 = 0x00000000F0F0F0F0#64) :
    let r := wordRegister i
    let out := runDecoded (transposeWordCode i) s
    out.readReg64 (.gpr r) = transposeBits (s.readReg64 (.gpr r)) ∧
    (∀ other : BitVec 5, other ≠ 10 → other ≠ r →
      out.readReg64 (.gpr other) = s.readReg64 (.gpr other)) ∧
    out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧ out.pc = s.pc + 48#64 := by
  let r := wordRegister i
  have apart (n : BitVec 5) (hi : 10 ≤ n.toNat) : r ≠ n := by
    intro eq
    have v := congrArg BitVec.toNat eq
    change (wordRegister i).toNat = _ at v
    rw [wordRegister_value] at v
    have := i.isLt
    omega
  have general := apart 31 (by decide)
  have scratch := apart 10 (by decide)
  let first := runDecoded (bitSwapCode r 11 7) s
  let second := runDecoded (bitSwapCode r 12 14) first
  let third := runDecoded (bitSwapCode r 13 28) second
  obtain ⟨valueA, regsA, memA, runA, spA, pcA⟩ :=
    bit_swap_effect s r 11 7 general scratch (by decide) (by decide) (by decide)
  obtain ⟨valueB, regsB, memB, runB, spB, pcB⟩ :=
    bit_swap_effect first r 12 14 general scratch (by decide) (by decide) (by decide)
  obtain ⟨valueC, regsC, memC, runC, spC, pcC⟩ :=
    bit_swap_effect second r 13 28 general scratch (by decide) (by decide) (by decide)
  have result : runDecoded (transposeWordCode i) s = third := by
    simp only [transposeWordCode, run_append]
    rfl
  dsimp only
  rw [result]
  refine ⟨?_, ?_, memC.trans (memB.trans memA), runC.trans (runB.trans runA),
    spC.trans (spB.trans spA), ?_⟩
  · change third.readReg64 (.gpr r) = _
    change first.readReg64 (.gpr r) = _ at valueA
    change second.readReg64 (.gpr r) = _ at valueB
    rw [valueC, valueB, valueA, regsA 12 (by decide) (apart 12 (by decide)).symm,
      regsB 13 (by decide) (apart 13 (by decide)).symm, regsA 13 (by decide) (apart 13 (by decide)).symm]
    change swapWithin (swapWithin (swapWithin (s.readReg64 (.gpr r)) (s.readReg64 .x11) 7)
      (s.readReg64 .x12) 14) (s.readReg64 .x13) 28 = _
    rw [mask7, mask14, mask28]
    rfl
  · intro other tmp dst
    exact (regsC other tmp dst).trans ((regsB other tmp dst).trans (regsA other tmp dst))
  · change third.pc = _
    change first.pc = _ at pcA
    change second.pc = _ at pcB
    rw [pcC, pcB, pcA, BitVec.add_assoc, BitVec.add_assoc]
    rfl

theorem transpose_word_replay (base : BitVec 64) (s : Arm64.State) (i : Fin 8)
    (pc : s.pc = base + BitVec.ofNat 64 (0xe0 + 48 * i.val))
    (loaded : ((routineImage bitsliceInstructions) base).CodeLoaded s.mem)
    (running : s.status = .Running)
    (mask7 : s.readReg64 .x11 = 0x00AA00AA00AA00AA#64)
    (mask14 : s.readReg64 .x12 = 0x0000CCCC0000CCCC#64)
    (mask28 : s.readReg64 .x13 = 0x00000000F0F0F0F0#64) :
    ∃ events, Replay ((routineImage bitsliceInstructions) base) s (transposeWordCode i) events
      (runDecoded (transposeWordCode i) s) := by
  have effect := transpose_word_effect s i mask7 mask14 mask28
  exact fragment_replay (transpose_word_bound i) pc loaded (effect.2.2.2.1.trans running)

end Crypto.AES128CTR.ARM64
