import Proofs.KzgShiftVals.ARMResources
import Proofs.KzgShiftVals.ARMCalls

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrInverse (decodeValue encodeValue)
open EthLib.Cryptography.Bls (Fr)

def scalarArea {base : Word} (c : Invocation base) (i : Nat) : Region :=
  valueArea (c.cpu.readReg64 .x0) c.n i

def fieldFactor {base : Word} (c : Invocation base) : Fr :=
  decodeValue (readLimbs c.cpu.mem (factorArea c.cpu).base).value

def inputResidue {base : Word} (c : Invocation base) (i : Nat) : Nat :=
  (readLimbs c.cpu.mem (scalarArea c i).base).value

def expectedResidue {base : Word} (c : Invocation base) (i : Nat) : Nat :=
  encodeValue (decodeValue (inputResidue c i) * Fr.powNat (fieldFactor c) i)

structure LoopAt {base : Word} (c : Invocation base) (s : State) (i : Nat) : Prop where
  pc : s.pc = base + 76#64
  live : s.status = .Running
  stack : s.sp = (localPower c.cpu).base
  values : s.readReg64 .x19 = c.cpu.readReg64 .x0
  count : s.readReg64 .x20 = BitVec.ofNat 64 c.n
  factor : s.readReg64 .x21 = (factorArea c.cpu).base
  index : s.readReg64 .x22 = BitVec.ofNat 64 i
  range : i ≤ c.n
  power : (readLimbs s.mem (localPower c.cpu).base).value = encodeValue (Fr.powNat (fieldFactor c) i)
  valuesDone : ∀ j < i, (readLimbs s.mem (scalarArea c j).base).value = expectedResidue c j
  valuesLeft : ∀ j, i ≤ j → j < c.n → readLimbs s.mem (scalarArea c j).base = readLimbs c.cpu.mem (scalarArea c j).base
  memory : MemoryChange c.cpu.mem s.mem (scope base c.cpu c.n).exclusive
  stackSaved : ∀ p, (savedArea c.cpu).Contains p → s.mem.cells p = (entered c.cpu).mem.cells p
  loaded : ∀ tag, (imageAt base tag).CodeLoaded s.mem

theorem scalar_valid {base : Word} (c : Invocation base) {i : Nat} (fits : i < c.n) :
    (scalarArea c i).Valid := value_valid c.valuesValid fits

theorem scalar_inside {base : Word} (c : Invocation base) {i : Nat} (fits : i < c.n) (p : Word)
    (inside : (scalarArea c i).Contains p) : (valuesArea (c.cpu.readReg64 .x0) c.n).Contains p :=
  value_inside c.valuesValid fits p inside

theorem fixed_untouched {base : Word} (c : Invocation base) (r : Region) (member : r ∈ fixedRegions base)
    (p : Word) (inside : r.Contains p) : ¬(scope base c.cpu c.n).exclusive p := by
  intro owned
  rcases owned with stack | values
  · exact c.stackFixed r member p ⟨stack, inside⟩
  · exact c.valuesFixed r member p ⟨values, inside⟩

theorem factor_untouched {base : Word} (c : Invocation base) (p : Word) (inside : (factorArea c.cpu).Contains p) :
    ¬(scope base c.cpu c.n).exclusive p := by
  intro owned
  rcases owned with stack | values
  · exact c.stackFactor p ⟨stack, inside⟩
  · exact c.valuesFactor p ⟨values, inside⟩

theorem starting_loop {base : Word} (c : Invocation base) :
    ∃ trace, trace.length = 19 ∧
      LinkedExecution (imageAt base) c.cpu trace (seeded (entered c.cpu)) ∧ LoopAt c (seeded (entered c.cpu)) 0 := by
  let s := entered c.cpu
  let t := seeded s
  have before := enter_fields c
  have after := seed_model c
  have one := seed_value c
  have stack : s.sp = (localPower c.cpu).base := before.stack
  have memory : MemoryChange s.mem t.mem (localPower c.cpu).Contains := by
    rw [after.memory, stack]
    exact write_scalar _ _ _ (local_valid c)
  have outside : MemoryChange c.cpu.mem t.mem (scope base c.cpu c.n).exclusive :=
    ((saved_memory c).weaken (fun p member => Or.inl (saved_inside c p member))).trans
      (memory.weaken (fun p member => Or.inl (local_inside c p member)))
  obtain ⟨trace, cost, replay⟩ := seed_linked c
  refine ⟨trace, cost, replay, ⟨?_, after.live.trans (before.live.trans c.live), after.stack.trans stack,
    after.values.trans before.values, after.count.trans (before.count.trans c.count),
    after.factor.trans before.factor, after.index, Nat.zero_le _, ?_, ?_, ?_, outside, ?_,
    fun tag => replay.keeps_code (c.loaded tag)⟩⟩
  · rw [after.pc, before.pc, c.pc, BitVec.add_assoc]
    rfl
  · rw [after.memory, stack, read_written, one, Fr.powNat_zero, FrInverse.encode_one, FrInverse.one_words_value]
  · intro j impossible
    omega
  · intro j _ fit
    have new := memory.read_scalar (scalar_valid c fit) (by change 32 ≤ 32; decide)
      (fun p member powerByte => c.stackValues p ⟨local_inside c p powerByte, scalar_inside c fit p member⟩)
    have old := (saved_memory c).read_scalar (scalar_valid c fit) (by change 32 ≤ 32; decide)
      (fun p member saved => c.stackValues p ⟨saved_inside c p saved, scalar_inside c fit p member⟩)
    exact new.trans old
  · intro p member
    exact memory.untouched p (fun owned => locals_separate c p ⟨owned, member⟩)

end Crypto.Kzg.ShiftVals.ARM64
