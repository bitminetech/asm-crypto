import Proofs.KzgShiftVals.RISCVChild

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (loaded CodeGrants)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.ShiftVals.ARM64 (MemoryChange)
open Crypto.Kzg.FrInverse (decodeValue encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)

def scalarArea {base : Addr} (c : Invocation base) (i : Nat) : Region :=
  valueArea (c.cpu.reg 10#5) c.n i

def fieldFactor {base : Addr} (c : Invocation base) : Fr :=
  decodeValue (readLimbs c.cpu.mem (factorArea c.cpu).base).value

def inputResidue {base : Addr} (c : Invocation base) (i : Nat) : Nat :=
  (readLimbs c.cpu.mem (scalarArea c i).base).value

def expectedResidue {base : Addr} (c : Invocation base) (i : Nat) : Nat :=
  encodeValue (decodeValue (inputResidue c i) * Fr.powNat (fieldFactor c) i)

structure LoopAt {base : Addr} (c : Invocation base) (s : CPU) (i : Nat) : Prop where
  pc : s.pc = base + 0x44#64
  stack : s.reg 2#5 = (localPower c.cpu).base
  values : s.reg 9#5 = c.cpu.reg 10#5
  count : s.reg 18#5 = BitVec.ofNat 64 c.n
  factor : s.reg 19#5 = (factorArea c.cpu).base
  index : s.reg 20#5 = BitVec.ofNat 64 i
  range : i ≤ c.n
  power : (readLimbs s.mem (localPower c.cpu).base).value = encodeValue (Fr.powNat (fieldFactor c) i)
  valuesDone : ∀ j < i, (readLimbs s.mem (scalarArea c j).base).value = expectedResidue c j
  valuesLeft : ∀ j, i ≤ j → j < c.n → readLimbs s.mem (scalarArea c j).base = readLimbs c.cpu.mem (scalarArea c j).base
  memory : MemoryChange c.cpu.mem s.mem (scope base c.cpu c.n).exclusive
  stackSaved : ∀ p, (savedArea c.cpu).Contains p → s.mem.cells p = (entered c.cpu).mem.cells p
  loaded : ∀ tag : Image, loaded tag.bytes (tag.address base) s
  executable : ∀ tag : Image, CodeGrants tag.bytes (tag.address base) s

theorem scalar_valid {base : Addr} (c : Invocation base) {i : Nat} (fits : i < c.n) :
    (scalarArea c i).Valid := value_valid c.valuesValid fits

theorem scalar_inside {base : Addr} (c : Invocation base) {i : Nat} (fits : i < c.n) (p : Addr)
    (inside : (scalarArea c i).Contains p) : (valuesArea (c.cpu.reg 10#5) c.n).Contains p :=
  value_inside c.valuesValid fits p inside

theorem factor_untouched {base : Addr} (c : Invocation base) (p : Addr) (inside : (factorArea c.cpu).Contains p) :
    ¬(scope base c.cpu c.n).exclusive p :=
  c.separated p (Or.inr (Or.inr (Or.inr (Or.inl inside))))

theorem child_power_apart {base : Addr} (c : Invocation base) :
    (childArea c.cpu).Disjoint (localPower c.cpu) := by
  have child : regionSlice (stackArea c.cpu) 0 80 = childArea c.cpu := by simp [regionSlice, childArea]
  rw [← child, ← power_slice]
  exact regionSlices_disjoint _ _ _ _ _ (stack_valid c) (by decide) (by change 112 ≤ 256; decide)

theorem value_windows {base : Addr} (c : Invocation base) {s : CPU}
    (memory : MemoryChange c.cpu.mem s.mem (scope base c.cpu c.n).exclusive)
    {i : Nat} (fits : i < c.n) : ReadWindow s (scalarArea c i) ∧ WriteWindow s (scalarArea c i) := by
  have aligned := value_aligned (c.cpu.reg 10#5) c.n i c.valuesAlign
  exact ⟨⟨scalar_valid c fits, aligned, fun p h => memory.readings p 1 (c.valuesRead p (scalar_inside c fits p h))⟩,
    ⟨scalar_valid c fits, aligned, fun p h => (memory.writings p 1).trans (c.valuesWrite p (scalar_inside c fits p h))⟩⟩

theorem power_windows {base : Addr} (c : Invocation base) {s : CPU}
    (memory : MemoryChange c.cpu.mem s.mem (scope base c.cpu c.n).exclusive) :
    ReadWindow s (localPower c.cpu) ∧ WriteWindow s (localPower c.cpu) := by
  have aligned : (localPower c.cpu).base.toNat % 8 = 0 := by have := aligned_frame c; omega
  exact ⟨⟨power_valid c, aligned, fun p h => memory.readings p 1 (c.stackRead p (power_inside c p h))⟩,
    ⟨power_valid c, aligned, fun p h => (memory.writings p 1).trans (c.stackWrite p (power_inside c p h))⟩⟩

theorem factor_window {base : Addr} (c : Invocation base) {s : CPU}
    (memory : MemoryChange c.cpu.mem s.mem (scope base c.cpu c.n).exclusive) :
    ReadWindow s (factorArea c.cpu) :=
  ⟨c.factorValid, c.factorAlign, fun p h => memory.readings p 1 (c.factorRead p h)⟩

end Crypto.Kzg.ShiftVals.RISCV64
