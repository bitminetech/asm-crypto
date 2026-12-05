import Proofs.BlsFpPow.ARMFirstDigit

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Kzg.FrInverse.ARM64 (decrement)

structure RoundEntry {base : Word} (c : Invocation base) (s : State) (left value : Nat) : Prop where
  accum : Accumulator c s value
  pc : s.pc = base + (if left = 0 then 404#64 else 280#64)
  cursor : left ≠ 0 → s.readReg64 .x21 = BitVec.ofNat 64 (left - 1)

theorem latch_registers (s : State) (condition : CondCode) (displacement : Word) (r : Reg)
    (different : r ≠ .x21) :
    (runDecoded [decrement, .bCond condition displacement] s).readReg64 r = s.readReg64 r := by
  simp only [decrement, runDecoded, execInstWithSvc]
  split <;> cases r
  all_goals try rfl
  all_goals
    rename_i index
    have indexNe : index ≠ 21#5 := fun h => different (by rw [h])
    simp [execAddSubImm, evalAddSub, State.advancePC, State.setPC, State.setPState,
      State.readReg64, State.readReg, State.writeReg64, State.writeReg, RegFile.read, RegFile.write, Reg.x21, indexNe]

theorem index_decreases (n : Nat) (positive : 0 < n) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  calc
    _ = BitVec.ofNat 64 (n - 1 + 1) - 1#64 := by rw [Nat.sub_add_cancel positive]
    _ = _ := by rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

set_option maxRecDepth 16000 in
theorem first_latched {base : Word} {c : Invocation base} {s : State} {v : Nat} {i : Fin 96}
    (accum : Accumulator c s v) (pc : s.pc = base + 272#64)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val) : RoundEntry c (runDecoded firstLatch s) i.val v := by
  let out := runDecoded firstLatch s
  have stepped := first_progress s i index
  have live : out.status = .Running := stepped.2.2.2.trans accum.frame.active
  have stack : out.sp = s.sp := latch_registers s .LT 128 .sp (by decide)
  have destination : out.readReg64 .x19 = s.readReg64 .x19 := latch_registers s .LT 128 .x19 (by decide)
  have exponent : out.readReg64 .x20 = s.readReg64 .x20 := latch_registers s .LT 128 .x20 (by decide)
  refine ⟨accum.move stepped.2.2.1 stack live destination exponent, ?_, ?_⟩
  · change out.pc = _
    have effect := stepped.1
    change out.pc = _ at effect
    rw [effect, pc]
    by_cases h : i.val = 0 <;> simp only [h, if_true, if_false, BitVec.add_assoc] <;> rfl
  · intro nz
    change out.readReg64 .x21 = _
    rw [stepped.2.1, index]
    exact index_decreases i.val (Nat.pos_of_ne_zero nz)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem initialize_accumulator {base : Word} (c : Invocation base) {s : State} (start : Scanned c s)
    (nonzero : rounds c.exponentWords.value 96 ≠ 0) (image : (imageAt base .wrapper).CodeLoaded s.mem) :
    let n := rounds c.exponentWords.value 96 - 1
    let v := digit c.exponentWords.value n
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ RoundEntry c out n v := by
  let n := rounds c.exponentWords.value 96 - 1
  let v := digit c.exponentWords.value n
  have fits : n < 96 := by
    have size := rounds_le c.exponentWords.value 96
    unfold n
    omega
  let active : Fin 96 := ⟨n, fits⟩
  let selected : Fin 16 := ⟨v, digit_bound _ _⟩
  obtain ⟨before, scan⟩ := start.scan
  have topPC : s.pc = base + 224#64 := by simpa only [nonzero, if_false] using scan.pc
  have chosen : s.readReg64 .x22 = BitVec.ofNat 64 selected.val := scan.digit nonzero
  obtain ⟨copied, _, path, accum, pc, counter⟩ := copy_initial_digit c start selected chosen topPC image
  have index : copied.readReg64 .x21 = BitVec.ofNat 64 active.val := counter.trans (scan.index nonzero)
  have result := first_latched (i := active) accum pc index
  have bytes : Checked 272 firstLatch := by decide +kernel
  obtain ⟨_, _, latch⟩ := wrapper_fragment bytes pc (path.keeps_code image) result.accum.frame.active
  exact ⟨_, _, path.append latch, result⟩

end Crypto.BlsFpPow.ARM64
