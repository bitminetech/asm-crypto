import Proofs.KzgShiftVals.X86SeedPath
import Proofs.KzgShiftVals.X86Multiply
import Proofs.HMACSHA256.X86FrameMemory

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Kzg.FrInverse (decodeValue encodeValue oneWords)
open Crypto.Kzg.FrMul.X86_64 (codeRegion)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister savedBase frame_saved_outside HmacRoutine enteredFrame)
open Crypto.ARM64.Imported (caller_outside_delta)
open EthLib.Cryptography.Bls (Fr)

def scalarArea {base : Val} (c : Invocation base) (i : Nat) : Region :=
  valueArea (c.cpu.regs.get .rdi) c.n i

def fieldFactor {base : Val} (c : Invocation base) : Fr :=
  decodeValue (readLimbs c.cpu.mem (factorArea c.cpu).base).value

def inputResidue {base : Val} (c : Invocation base) (i : Nat) : Nat :=
  (readLimbs c.cpu.mem (scalarArea c i).base).value

def expectedResidue {base : Val} (c : Invocation base) (i : Nat) : Nat :=
  encodeValue (decodeValue (inputResidue c i) * Fr.powNat (fieldFactor c) i)

structure LoopAt {base : Val} (c : Invocation base) (s : Cpu) (i : Nat) : Prop where
  pc : s.rip = base + 0x43#64
  live : s.ms = none
  stack : s.regs.get .rsp = (powerArea c.cpu).base
  values : s.regs.get .rbx = c.cpu.regs.get .rdi
  count : s.regs.get .rbp = BitVec.ofNat 64 c.n
  factor : s.regs.get .r12 = (factorArea c.cpu).base
  index : s.regs.get .r13 = BitVec.ofNat 64 i
  range : i ≤ c.n
  power : (readLimbs s.mem (powerArea c.cpu).base).value = encodeValue (Fr.powNat (fieldFactor c) i)
  valuesDone : ∀ j < i, (readLimbs s.mem (scalarArea c j).base).value = expectedResidue c j
  valuesLeft : ∀ j, i ≤ j → j < c.n → readLimbs s.mem (scalarArea c j).base = readLimbs c.cpu.mem (scalarArea c j).base
  memory : MemoryFrame c.cpu.mem s.mem (scope base c.cpu c.n).exclusive
  saved : ∀ p, (savedArea c.cpu).Contains p → (byteView s.mem).cells p = (byteView (entered c.cpu).mem).cells p
  wrapper : loaded x86Instructions base s
  multiply : Crypto.Kzg.FrMul.X86_64.loaded (multiplyBase base) s

theorem scalar_valid {base : Val} (c : Invocation base) {i : Nat} (fit : i < c.n) :
    (scalarArea c i).Valid := value_valid c.valuesValid fit

theorem scalar_inside {base : Val} (c : Invocation base) {i : Nat} (fit : i < c.n)
    (p : Val) (inside : (scalarArea c i).Contains p) : (valuesArea (c.cpu.regs.get .rdi) c.n).Contains p :=
  value_inside c.valuesValid fit p inside

theorem power_valid {base : Val} (c : Invocation base) : (powerArea c.cpu).Valid := by
  rw [← power_slice]
  exact area_valid c (by decide : 48 + 32 ≤ 168)

theorem power_inside {base : Val} (c : Invocation base) (p : Val) (held : (powerArea c.cpu).Contains p) :
    (stackArea c.cpu).Contains p := area_inside c (by decide : 48 + 32 ≤ 168) p ((power_slice c.cpu).symm ▸ held)

theorem saved_inside {base : Val} (c : Invocation base) (p : Val) (held : (savedArea c.cpu).Contains p) :
    (stackArea c.cpu).Contains p := area_inside c (by decide : 120 + 48 ≤ 168) p held

theorem saved_base (s : Cpu) : (savedArea s).base = savedBase s := by
  change s.regs.get .rsp - 168#64 + 120#64 = s.regs.get .rsp - 48#64
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem entry_mem (s : Cpu) : (entered s).mem = (enteredFrame HmacRoutine.entry s).mem := rfl

theorem same_cell_of_read {m n : Mem} {p : Val} (same : m.read p = n.read p) :
    (byteView m).cells p = (byteView n).cells p := by
  simp only [byteView, Arm64.Memory.ofFn, same]

theorem saved_frame {base : Val} (c : Invocation base) :
    MemoryFrame c.cpu.mem (entered c.cpu).mem (savedArea c.cpu).Contains := by
  intro p none
  have valid := area_valid c (by decide : 120 + 48 ≤ 168)
  have past := caller_outside_delta (savedArea c.cpu) valid p none
  rw [saved_base] at past
  rw [entry_mem]
  exact same_cell_of_read (frame_saved_outside HmacRoutine.entry c.cpu p past)

def startTrace (s : Cpu) : List Event := wrapperEvents enter s ++ wrapperEvents seedPower (entered s)

def started (s : Cpu) : Cpu := seeded (entered s)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6500000 in
attribute [local irreducible] entered in
theorem starting_loop {base : Val} (c : Invocation base) :
    LinkedReplay base c.authority c.cpu (startTrace c.cpu) (started c.cpu) ∧ LoopAt c (started c.cpu) 0 := by
  let s := entered c.cpu
  let t := started c.cpu
  have rights : CodeAuthority x86Instructions base c.authority := ⟨c.code.code, c.code.separate⟩
  have mulRights : CodeAuthority Crypto.Kzg.FrMul.x86Instructions (multiplyBase base) c.authority :=
    ⟨c.multiplyCode.code, c.multiplyCode.separate⟩
  have prefixNative := entry_replay c
  obtain ⟨seed, fields⟩ := seed_linked c (prefixNative.keeps_code rights c.image)
  have native : LinkedReplay base c.authority c.cpu (startTrace c.cpu) t := prefixNative.append seed
  have initial := enter_fields c.cpu
  have old := saved_frame c
  have localEffect : MemoryFrame s.mem t.mem (powerArea c.cpu).Contains := by
    exact copy32_frame (power_valid c) rfl (by
      have h := fields.memory
      rw [initial.stack] at h
      exact h)
  have mixFrame := (old.weaken (saved_inside c)).trans (localEffect.weaken (power_inside c))
  have ambient : MemoryFrame c.cpu.mem t.mem (scope base c.cpu c.n).exclusive :=
    mixFrame.weaken (fun _ h => Or.inl h)
  have setupValue : readLimbs t.mem (powerArea c.cpu).base = oneWords := by
    have copied := copy32_value fields.memory
    rw [initial.stack] at copied
    have member : literalArea base ∈ fixedRegions base c.cpu := by simp [fixedRegions]
    have literal := old.read_scalar (c.fixedValid _ member) (by decide : 32 ≤ 32)
      (fun p h => fun oldStack => c.stackFixed _ member p ⟨saved_inside c p oldStack, h⟩)
    exact copied.trans (literal.trans c.oneBytes)
  have countMember : countArea c.cpu ∈ fixedRegions base c.cpu := by simp [fixedRegions]
  have keptCount := old.read_word (c.fixedValid _ countMember)
    (fun p h saved => c.stackFixed _ countMember p ⟨saved_inside c p saved, h⟩)
    0 (by change 0 + 8 ≤ 8; decide)
  have count : s.regs.get .rbp = BitVec.ofNat 64 c.n := by
    have kept : s.mem.readSize .q (c.cpu.regs.get .rsi) =
      c.cpu.mem.readSize .q (c.cpu.regs.get .rsi) := by simpa [countArea] using keptCount
    have savedCount := initial.count
    rw [← initial.memory] at savedCount
    exact savedCount.trans (kept.trans c.count)
  refine ⟨native, ⟨?_, fields.live, fields.stack.trans initial.stack, fields.values.trans initial.values,
    fields.count.trans count, fields.factor.trans initial.factor, fields.index,
    Nat.zero_le _, ?_, fun _ h => (Nat.not_lt_zero _ h).elim, ?_, ambient, ?_,
    native.keeps_code rights c.image, native.keeps_code mulRights c.multiplyImage⟩⟩
  · change (seeded (entered c.cpu)).rip = _
    rw [fields.rip, initial.rip, c.pc, BitVec.add_assoc]
    rfl
  · rw [setupValue, Fr.powNat_zero]
    decide +kernel
  · intro j _ fit
    exact mixFrame.read_scalar (scalar_valid c fit) (by decide : 32 ≤ 32)
      (fun p h => fun atStack => c.stackValues p ⟨atStack, scalar_inside c fit p h⟩)
  · intro p held
    exact localEffect p (fun h => Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _
      c.stack_valid (by decide : 48 + 32 ≤ 120) (by decide : 120 + 48 ≤ 168) p
      ⟨(power_slice c.cpu).symm ▸ h, held⟩)

end Crypto.Kzg.ShiftVals.X86_64
