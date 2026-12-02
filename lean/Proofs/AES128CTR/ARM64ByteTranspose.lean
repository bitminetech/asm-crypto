import Proofs.AES128CTR.ARM64Transpose

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded reg_advance reg_write_gpr)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)

def byteSwapCode (swap : WordSwap) : List Arm64.Instr :=
  let a := Arm64.Reg.gpr (wordRegister swap.left)
  let b := Arm64.Reg.gpr (wordRegister swap.right)
  [.logicalShift .W64 .EOR .x10 b a .LSR swap.distance,
   .logicalImm .W64 .AND .x10 .x10 swap.mask,
   .logicalShift .W64 .EOR b b .x10 .LSL 0,
   .logicalShift .W64 .EOR a a .x10 .LSL swap.distance]

def byteTransposeCode : List Arm64.Instr := byteSwaps.flatMap byteSwapCode

def wordState (s : Arm64.State) : Words := fun i => s.readReg64 (.gpr (wordRegister i))

def outsideWords (r : BitVec 5) : Prop := r.toNat < 2 ∨ 10 < r.toNat

private theorem wordRegister_value (i : Fin 8) : (wordRegister i).toNat = 2 + i.val := by
  unfold wordRegister
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := i.isLt
  omega

private theorem wordRegister_inj {i j : Fin 8} (eq : wordRegister i = wordRegister j) : i = j := by
  apply Fin.ext
  have values := congrArg BitVec.toNat eq
  rw [wordRegister_value, wordRegister_value] at values
  omega

private theorem wordRegister_apart (i : Fin 8) (r : BitVec 5) (above : 10 ≤ r.toNat) : wordRegister i ≠ r := by
  intro eq
  have values := congrArg BitVec.toNat eq
  rw [wordRegister_value] at values
  have := i.isLt
  omega

private theorem eorRight (s : Arm64.State) (d a b : Arm64.Reg) (distance : Nat) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.logicalShift .W64 .EOR d a b .LSR distance) s =
      (s.writeReg64 d (s.readReg64 a ^^^ (s.readReg64 b >>> (distance % 64)))).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64]

private theorem eorLeft (s : Arm64.State) (d a b : Arm64.Reg) (distance : Nat) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.logicalShift .W64 .EOR d a b .LSL distance) s =
      (s.writeReg64 d (s.readReg64 a ^^^ (s.readReg64 b <<< (distance % 64)))).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64]

private theorem andImmediate (s : Arm64.State) (d a : Arm64.Reg) (mask : BitVec 64) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.logicalImm .W64 .AND d a mask) s =
      (s.writeReg64 d (s.readReg64 a &&& mask)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.State.readReg, Arm64.State.writeReg]

set_option maxRecDepth 4096 in
theorem swap_effect (s : Arm64.State) (swap : WordSwap) (distinct : swap.left ≠ swap.right)
    (short : swap.distance < 64) :
    let out := runDecoded (byteSwapCode swap) s
    wordState out = swap.transform (wordState s) ∧ out.mem = s.mem ∧
      out.status = s.status ∧ out.sp = s.sp ∧ out.pc = s.pc + 16#64 := by
  have noZero (i : Fin 8) : wordRegister i ≠ 31#5 := wordRegister_apart i _ (by decide)
  have noScratch (i : Fin 8) : wordRegister i ≠ 10#5 := wordRegister_apart i _ (by decide)
  have scratchApart (i : Fin 8) : 10#5 ≠ wordRegister i := (noScratch i).symm
  have different : wordRegister swap.left ≠ wordRegister swap.right := fun eq => distinct (wordRegister_inj eq)
  simp only [byteSwapCode, runDecoded, Arm64.Reg.x10, eorRight, eorLeft, andImmediate]
  constructor
  · funext i
    have regApart (j : Fin 8) (h : i ≠ j) : wordRegister i ≠ wordRegister j := fun eq => h (wordRegister_inj eq)
    by_cases left : i = swap.left
    · subst i
      simp only [wordState, WordSwap.transform, swapWords, reg_advance, reg_write_gpr, noZero, noScratch,
        different, scratchApart, eq_self, if_true, if_false, Nat.zero_mod, Nat.mod_eq_of_lt short,
        BitVec.shiftLeft_zero, show (10#5 : BitVec 5) ≠ 31#5 by decide]
    · by_cases right : i = swap.right
      · subst i
        simp only [wordState, WordSwap.transform, swapWords, reg_advance, reg_write_gpr, noZero, noScratch,
          different, Ne.symm different, left, eq_self, if_true, if_false, Nat.zero_mod, Nat.mod_eq_of_lt short,
          BitVec.shiftLeft_zero, show (10#5 : BitVec 5) ≠ 31#5 by decide]
      · simp only [wordState, WordSwap.transform, swapWords, reg_advance, reg_write_gpr, noZero, noScratch,
          regApart _ left, regApart _ right, left, right, if_false, show (10#5 : BitVec 5) ≠ 31#5 by decide]
  · simp [Arm64.State.advancePC, Arm64.State.writeReg64, BitVec.add_assoc]

private theorem run_append (a b : List Arm64.Instr) (s : Arm64.State) :
    runDecoded (a ++ b) s = runDecoded b (runDecoded a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op rest ih => exact ih (Arm64.execInstWithSvc Arm64.noSyscalls op s)

private theorem swapKeepsRegister (s : Arm64.State) (swap : WordSwap) (r : BitVec 5)
    (external : outsideWords r) :
    (runDecoded (byteSwapCode swap) s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have skip (i : Fin 8) : r ≠ wordRegister i := by
    intro eq
    have n := congrArg BitVec.toNat eq
    rw [wordRegister_value] at n
    have := i.isLt
    rcases external with low | high <;> omega
  have skipScratch : r ≠ 10#5 := by
    intro eq
    exact (by unfold outsideWords; decide : ¬outsideWords 10#5) (eq ▸ external)
  have live (i : Fin 8) : wordRegister i ≠ 31#5 := wordRegister_apart i _ (by decide)
  by_cases zero : r = 31#5
  · subst r
    rfl
  · simp only [byteSwapCode, runDecoded, Arm64.Reg.x10, eorRight, eorLeft, andImmediate,
      reg_advance, reg_write_gpr, zero, live, skipScratch, skip, if_false,
      show (10#5 : BitVec 5) ≠ 31#5 by decide]

theorem byte_transpose_registers (s : Arm64.State) (r : BitVec 5) (external : outsideWords r) :
    (runDecoded byteTransposeCode s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  unfold byteTransposeCode
  generalize byteSwaps = swaps
  induction swaps generalizing s with
  | nil => rfl
  | cons swap rest ih =>
    simp only [List.flatMap_cons, run_append, ih]
    exact swapKeepsRegister s swap r external

private theorem swapSequence (swaps : List WordSwap) (s : Arm64.State)
    (distinct : ∀ swap ∈ swaps, swap.left ≠ swap.right)
    (short : ∀ swap ∈ swaps, swap.distance < 64) :
    let out := runDecoded (swaps.flatMap byteSwapCode) s
    wordState out = swaps.foldl (fun words swap => swap.transform words) (wordState s) ∧
      out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧
      out.pc = s.pc + BitVec.ofNat 64 (16 * swaps.length) := by
  induction swaps generalizing s with
  | nil => simp [runDecoded]
  | cons first rest ih =>
    simp only [List.flatMap_cons, run_append, List.foldl_cons, List.length_cons]
    obtain ⟨words, mem, live, sp, pc⟩ := swap_effect s first (distinct _ List.mem_cons_self) (short _ List.mem_cons_self)
    obtain ⟨words', mem', live', sp', pc'⟩ := ih (runDecoded (byteSwapCode first) s)
      (fun i hi => distinct i (List.mem_cons_of_mem _ hi)) (fun i hi => short i (List.mem_cons_of_mem _ hi))
    refine ⟨by rw [words', words], mem'.trans mem, live'.trans live, sp'.trans sp, ?_⟩
    rw [pc', pc, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_comm (16#64)]

theorem byte_transpose_effect (s : Arm64.State) :
    let out := runDecoded byteTransposeCode s
    wordState out = transposeBytes (wordState s) ∧ out.mem = s.mem ∧
      out.status = s.status ∧ out.sp = s.sp ∧ out.pc = s.pc + 192#64 := by
  have table : byteSwaps.all (fun swap => decide (swap.left ≠ swap.right ∧ swap.distance < 64)) = true := by
    decide +kernel
  have bound (swap : WordSwap) (inside : swap ∈ byteSwaps) :=
    of_decide_eq_true (List.all_eq_true.mp table swap inside)
  apply swapSequence byteSwaps s
  · exact fun swap inside => (bound swap inside).1
  · exact fun swap inside => (bound swap inside).2

def transposeByteOffset (inverse : Bool) : Nat := if inverse then 0x20 else 0x264

def byteTransposeImage (inverse : Bool) : BitVec 64 → Arm64.Program :=
  routineImage ((bitsliceInstructions.drop (transposeByteOffset inverse / 4)).take byteTransposeCode.length)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem byte_transpose_bound (inverse : Bool) :
    checkStraightLine (byteTransposeImage inverse) 0 byteTransposeCode = true := by
  cases inverse <;> decide +kernel

end Crypto.AES128CTR.ARM64
