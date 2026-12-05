import Proofs.KzgFrPow.ARMPublicBody
import Proofs.KzgFrPow.WordLayout
import Proofs.KzgFrInverse.ARMSchedule

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells)
open Crypto.Kzg.FrInverse.ARM64 (Word imageAt powerCode productCode poolRegion PowerInputs localArea sourceArea
  outputArea literalOne literalExponent nonvolatile_saved path_keeps transfer_abi)
open Crypto.Kzg.FrSub (ScalarBytes)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE ofLE_toLE)

def exponentAt (s : State) : ExponentWords :=
  .ofNat (readLimbs s.mem (literalExponent s).base).value

theorem exponent_at_word (s : State) (i : Nat) (fit : i < 4) :
    s.mem.read64 ((literalExponent s).base + BitVec.ofNat 64 (8 * i)) = (exponentAt s).word i := by
  change _ = limb (readLimbs s.mem (literalExponent s).base).value i
  rw [value_limb _ i fit]
  interval_cases i <;> simp [readLimbs, limbAt]

def scope (base : Word) (s : State) : BorrowScope where
  shared p := (powerCode base).Contains p ∨ (productCode base).Contains p ∨
    (poolRegion base).Contains p ∨ (literalOne s).Contains p ∨
    ((literalExponent s).Contains p ∧ ¬(outputArea s).Contains p) ∨
    ((sourceArea s).Contains p ∧ ¬(outputArea s).Contains p)
  exclusive p := (localArea s).Contains p ∨ (outputArea s).Contains p

structure Invocation (base : Word) where
  cpu : State
  ready : PowerInputs base cpu (exponentAt cpu)
  permissions : ScopedPermissions (scope base cpu) cpu.mem

def Invocation.Environment {base : Word} (c : Invocation base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

structure PublicCall {base : Word} (a b : Invocation base) : Prop where
  stack : a.cpu.sp = b.cpu.sp
  destination : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0
  input : a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1
  table : a.cpu.readReg64 .x2 = b.cpu.readReg64 .x2
  exponent : (exponentAt a.cpu).value = (exponentAt b.cpu).value
  link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

theorem Invocation.exponent_fits {base : Word} (c : Invocation base) : (exponentAt c.cpu).value < 2 ^ 256 :=
  limbs_fit (readLimbs c.cpu.mem (literalExponent c.cpu).base)

def serial (s : State) := powerSerial (exponentAt s) s

theorem paired {base : Word} {a b : Invocation base} (known : PublicCall a b) :
    ∃ trace, trace.length ≤ stepBound ∧
      LinkedExecution (imageAt base) a.cpu trace (serial a.cpu) ∧
      LinkedExecution (imageAt base) b.cpu trace (serial b.cpu) := by
  have equal : exponentAt a.cpu = exponentAt b.cpu := congrArg ExponentWords.ofNat known.exponent
  have right : PowerInputs base b.cpu (exponentAt a.cpu) := equal.symm ▸ b.ready
  obtain ⟨trace, bound, aPath, bPath⟩ :=
    power_paired a.ready right a.exponent_fits known.stack known.destination known.input known.table known.link
  exact ⟨trace, bound, aPath, by
    change LinkedExecution (imageAt base) b.cpu trace (powerSerial (exponentAt b.cpu) b.cpu)
    rw [← equal]
    exact bPath⟩

def inputBytes (s : State) : ScalarBytes := toLE 32 (readLimbs s.mem (sourceArea s).base).value
def exponentBytes (s : State) : ScalarBytes := toLE 32 (exponentAt s).value
def resultBytes (s t : State) : ScalarBytes := toLE 32 (readLimbs t.mem (outputArea s).base).value

structure Result {base : Word} (c : Invocation base) (out : State) : Prop where
  pc : out.pc = c.cpu.readReg64 .lr
  abi : ModeledCPUABI c.cpu out
  status : out.status = .Running
  value : resultBytes c.cpu out = referenceBytes (inputBytes c.cpu) (exponentBytes c.cpu)
  frame : ∀ p, (scope base c.cpu).protected p → ¬(localArea c.cpu).Contains p →
    ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem output_held {base : Word} (c : Invocation base) {s t : State}
    (agree : SameCellsOn (scope base c.cpu).protected s.mem t.mem) :
    readLimbs t.mem (outputArea c.cpu).base = readLimbs s.mem (outputArea c.cpu).base := by
  let p := (outputArea c.cpu).base
  have word (off : Nat) (fits : off + 8 ≤ 32) :
      t.mem.read64 (p + BitVec.ofNat 64 off) = s.mem.read64 (p + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro j
    apply Eq.symm
    apply agree
    apply Or.inr
    apply Or.inr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.ready.output _ (by change off + j.val < 32; have := j.isLt; omega)
  have low : t.mem.read64 p = s.mem.read64 p := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using word 0 (by decide)
  change readLimbs t.mem p = readLimbs s.mem p
  simp only [readLimbs, low, word 8 (by decide), word 16 (by decide), word 24 (by decide)]

private theorem user_reference (s t : State)
    (returned : (readLimbs t.mem (outputArea s).base).value = answer (exponentAt s) s) :
    resultBytes s t = referenceBytes (inputBytes s) (exponentBytes s) := by
  have baseFit : (readLimbs s.mem (sourceArea s).base).value < 256 ^ 32 :=
    (readLimbs s.mem (sourceArea s).base).value_lt
  have expFit : (exponentAt s).value < 256 ^ 32 := limbs_fit (readLimbs s.mem (literalExponent s).base)
  rw [resultBytes, returned, answer, referenceBytes, FrInverse.encode, FrInverse.decode, inputBytes, exponentBytes,
    exponentValue, ofLE_toLE, ofLE_toLE, Nat.mod_eq_of_lt baseFit, Nat.mod_eq_of_lt expFit]
  rfl

private theorem serial_facts {base : Word} (c : Invocation base) :
    Crypto.Kzg.FrInverse.ARM64.PowerResult base c.cpu (serial c.cpu) (answer (exponentAt c.cpu) c.cpu) :=
  serial_result c.ready c.exponent_fits

attribute [local irreducible] serial

private theorem result_of_schedule {base : Word} (c : Invocation base) {t out : State}
    (actual : Crypto.Kzg.FrInverse.ARM64.PowerResult base c.cpu t (answer (exponentAt c.cpu) c.cpu))
    (abi : ModeledCPUABI c.cpu t)
    (projection : CPUProjection t = CPUProjection out)
    (memory : SameCellsOn (scope base c.cpu).protected t.mem out.mem) : Result c out := by
  have value := congrArg Crypto.P256.ModAdd.Words.value (output_held c memory)
  refine ⟨(congrArg State.pc projection).symm.trans actual.pc, transfer_abi abi projection,
    (congrArg State.status projection).symm.trans actual.status,
    user_reference c.cpu out (value.trans actual.value), ?_⟩
  intro p held stack destination
  exact (memory p held).symm.trans (actual.frame p stack destination)

private theorem power_abi {base : Word} {s t : State} {trace : List InstructionObservation} {v : Nat}
    (run : LinkedExecution (imageAt base) s trace t)
    (actual : Crypto.Kzg.FrInverse.ARM64.PowerResult base s t v) : ModeledCPUABI s t :=
  let kept := path_keeps run
  ⟨nonvolatile_saved _ _ actual.saved (kept.regs 18#5 rfl), actual.sp, kept.vectors, kept.fpsr, kept.threadPointer⟩

theorem schedule {base : Word} (c : Invocation base) {trace : List InstructionObservation}
    (run : LinkedExecution (imageAt base) c.cpu trace (serial c.cpu)) (env : c.Environment) :
    ∃ out, LinkedSchedule (imageAt base) env 0 c.cpu trace out ∧ Result c out ∧
      ∀ event ∈ trace, CallAccess (scope base c.cpu) (observedAccessEvent event) := by
  obtain ⟨out, advanced, projected, kept⟩ := run.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  have actual := serial_facts c
  exact ⟨out, advanced, result_of_schedule c actual (power_abi run actual) projected kept,
    run.borrowed_accesses c.permissions⟩

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.cpu
  accesses event := [observedAccessEvent event]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound _ := stepBound
  scheduled := fun {base} c env ev out => LinkedSchedule (imageAt base) env 0 c.cpu ev out
  costed := fun {base} c env profile ev out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu ev out ∧ cost = (ev.map profile).sum
  samePublic := PublicCall

namespace kzg_fr_pow

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨trace, bound, path, _⟩ := paired (a := c) (b := c) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨out, executed, result, allowed⟩ := schedule c path env
    exact ⟨out, trace, executed, bound, result, fun e seen p belongs =>
      (List.mem_singleton.mp belongs).symm ▸ allowed e seen⟩
  · intro base a b envA envB same profile
    obtain ⟨trace, _, pathA, pathB⟩ := paired same
    obtain ⟨outA, schedulesA, _, _⟩ := schedule a pathA envA
    obtain ⟨outB, schedulesB, _, _⟩ := schedule b pathB envB
    exact ⟨outA, outB, trace, (trace.map profile).sum, ⟨schedulesA, rfl⟩, ⟨schedulesB, rfl⟩⟩

#print axioms equal

end kzg_fr_pow
end Crypto.Kzg.FrPow.ARM64
