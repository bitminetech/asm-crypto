import Proofs.P256ModPow.X86EntryResources

namespace Crypto.P256.ModPow.X86_64

open X86
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.Kzg.FrMul.X86_64 (outputWord)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.X25519.Mul.X86_64 (writes writes_byteView)
open Crypto.X86_64 (byteView byteView_read)

private theorem copy_word (source : Mem) (src : Val) (i : Nat) (fits : i < 4) :
    source.readSize .q (src + BitVec.ofNat 64 (8 * i)) = outputWord (readLimbs source src) i := by
  have index : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases index with rfl | rfl | rfl | rfl
  · change source.readSize .q (src + 0#64) = source.readSize .q src
    rw [BitVec.add_zero]
  · rfl
  · rfl
  · rfl

private theorem same_words (m : Arm64.Memory) (p : Val) (left right : Nat → Val) (n : Nat)
    (same : ∀ i < n, left i = right i) : writeWords m p left n = writeWords m p right n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [writeWords, writeWords, ih (fun i hi => same i (by omega)), same n (by omega)]

attribute [local irreducible] writes in
theorem copied_limbs (m source : Mem) (p src : Val) :
    readLimbs (writes m p (fun i => source.readSize .q (src + BitVec.ofNat 64 (8 * i))) 4) p =
      readLimbs source src := by
  let values := fun i => source.readSize .q (src + BitVec.ofNat 64 (8 * i))
  have memory : byteView (writes m p values 4) =
      writeWords (byteView m) p (outputWord (readLimbs source src)) 4 :=
    (writes_byteView m p values 4).trans (same_words _ _ _ _ _ (copy_word source src))
  exact written_limbs (m := m) (out := writes m p values 4) p (readLimbs source src) memory

theorem four_writes_outside (m : Mem) (r : Region) (extent : r.Valid) (size : 32 ≤ r.bytes)
    (values : Nat → Val) (p : Val) (away : ¬r.Contains p) :
    (writes m r.base values 4).read p = m.read p := by
  have same := writeWords_outside (byteView m) r.base values 4 p
    (size.trans (caller_outside_delta r extent p away))
  rw [← writes_byteView] at same
  simpa only [byteView_read] using read8_of_cell p same

namespace Invocation
variable {base : Val} (c : Invocation base)

attribute [local irreducible] opened loopStart

theorem initialized_byte (p : Val) (keepInput : ¬(inputSlot (opened c.cpu)).Contains p)
    (keepResult : ¬(resultSlot (opened c.cpu)).Contains p) :
    c.loopStart.mem.read p = (opened c.cpu).mem.read p := by
  let s := opened c.cpu
  have first := four_writes_outside s.mem (inputSlot s) c.opened_layout.input_valid (by change 32 ≤ 32; decide)
    (fun i => s.mem.readSize .q (s.regs.get .rsi + BitVec.ofNat 64 (8 * i))) p
    keepInput
  have second := four_writes_outside (baseMemory s) (resultSlot s) c.opened_layout.result_valid (by change 32 ≤ 32; decide)
    (fun i => s.mem.readSize .q (s.regs.get .r12 + BitVec.ofNat 64 (40 + 8 * i))) p
    keepResult
  rw [input_slot_base] at first
  rw [result_slot_base] at second
  rw [c.entered.memory, initializedMemory]
  exact second.trans first

theorem ready_byte (p : Val) (keep : ¬(stack c.cpu).Contains p) :
    c.loopStart.mem.read p = c.cpu.mem.read p :=
  (c.initialized_byte p (fun h => keep (c.input_slot_inside p h)) (fun h => keep (c.result_slot_inside p h))).trans
    (c.original_byte p keep)

theorem ready_table_value : tableModulus c.loopStart = initialModulus c.cpu := by
  have same : (constantTable c.loopStart).base = (constants c.cpu).base := by
    rw [c.ready_table, c.opened_table]
    change (constants c.cpu).base + 0#64 = _
    exact BitVec.add_zero _
  unfold tableModulus
  rw [same, read_limbs_of_agreement c.cpu.mem c.loopStart.mem (constants c.cpu) c.config.extent (by decide : 32 ≤ 72)
    (fun p h => c.ready_byte p (fun k => c.frameTable p ⟨k, h⟩))]

theorem ready_inverse_value : tableInverse c.loopStart = initialInverse c.cpu := by
  have same : (constantTable c.loopStart).base = (constants c.cpu).base := by
    rw [c.ready_table, c.opened_table]
    change (constants c.cpu).base + 0#64 = _
    exact BitVec.add_zero _
  unfold tableInverse
  rw [same, read_word_of_agreement c.cpu.mem c.loopStart.mem (constants c.cpu) c.config.extent
    (fun p h => c.ready_byte p (fun k => c.frameTable p ⟨k, h⟩)) 32 (by decide : 40 ≤ 72)]

theorem ready_exponent_value : exponentValue c.loopStart = initialExp c.cpu := by
  unfold exponentValue
  rw [c.ready_exponent, c.opened_exp, read_limbs_of_agreement c.cpu.mem c.loopStart.mem (exponentInput c.cpu)
    c.exponent.extent (by decide : 32 ≤ 32) (fun p h => c.ready_byte p (fun k => c.frameExponent p ⟨k, h⟩))]

theorem ready_input_limbs : readLimbs c.loopStart.mem (inputSlot c.loopStart).base =
    readLimbs c.cpu.mem (input c.cpu).base := by
  let s := opened c.cpu
  let values : Nat → Val := fun i => s.mem.readSize .q (s.regs.get .r12 + BitVec.ofNat 64 (40 + 8 * i))
  have away := Crypto.HMACSHA256.regionSlices_disjoint (workArea s) 56 32 88 32
    c.opened_layout.area (by decide) (by change 120 ≤ 120; decide)
  have mem := read_limbs_of_agreement (baseMemory s) c.loopStart.mem (inputSlot s)
    c.opened_layout.input_valid (by change 32 ≤ 32; decide)
    (fun p within => by
      rw [c.entered.memory, initializedMemory, ← result_slot_base]
      exact four_writes_outside _ _ c.opened_layout.result_valid (by change 32 ≤ 32; decide) values p
        (fun hit => away p ⟨within, hit⟩))
  rw [c.ready_input, mem, baseMemory, input_slot_base, copied_limbs, c.original_input]

theorem ready_one_limbs : readLimbs c.loopStart.mem (resultSlot c.loopStart).base =
    readLimbs c.cpu.mem ((constants c.cpu).base + 40#64) := by
  let s := opened c.cpu
  have values (i : Nat) : s.regs.get .r12 + BitVec.ofNat 64 (40 + 8 * i) =
      (s.regs.get .r12 + 40#64) + BitVec.ofNat 64 (8 * i) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  rw [c.ready_result, c.entered.memory, initializedMemory, result_slot_base]
  have same : (fun i => (opened c.cpu).mem.readSize .q ((opened c.cpu).regs.get .r12 + BitVec.ofNat 64 (40 + 8 * i))) =
      (fun i => s.mem.readSize .q ((s.regs.get .r12 + 40#64) + BitVec.ofNat 64 (8 * i))) :=
    funext fun i => congrArg (s.mem.readSize .q) (values i)
  rw [same, copied_limbs, c.original_one]

theorem ready_input_value : multiplicand c.loopStart = initialBase c.cpu :=
  congrArg Crypto.P256.ModAdd.Words.value c.ready_input_limbs

theorem ready_one_value : accumulator c.loopStart = encodeMont (initialModulus c.cpu) 1 :=
  (congrArg Crypto.P256.ModAdd.Words.value c.ready_one_limbs).trans c.one

theorem ready_round : RoundReady c.loopStart := by
  refine ⟨c.ready_layout, ?_, ?_, ?_⟩
  · rw [c.ready_table_value, c.ready_inverse_value]
    exact c.modulo
  · rw [c.ready_table_value, c.ready_input_value]
    exact c.reduced
  · rw [c.ready_one_value, c.ready_table_value]
    exact Nat.mod_lt _ c.modulo.positive

theorem ready_seed : accumulator c.loopStart =
    referenceValue (tableModulus c.loopStart) (multiplicand c.loopStart) (exponentValue c.loopStart / 2 ^ 256) := by
  rw [c.ready_table_value, c.ready_exponent_value, c.ready_one_value]
  have fits : initialExp c.cpu < 2 ^ 256 := (readLimbs c.cpu.mem (exponentInput c.cpu).base).value_lt
  simp only [Nat.div_eq_of_lt fits, referenceValue, pow_zero]

def loopEnd : Cpu := runRounds 256 c.loopStart

theorem loop_completed : CompleteRounds 256 c.loopStart c.loopEnd :=
  rounds_effect c.round_code 256 c.loopStart (by decide) (fun _ => c.loop_start_pc) c.entered.live c.ready_round
    (fun _ => c.entered.index) c.ready_seed

end Invocation

end Crypto.P256.ModPow.X86_64
