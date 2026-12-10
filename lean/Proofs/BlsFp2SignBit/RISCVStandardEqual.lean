import Proofs.BlsFp2SignBit.RISCVStandardTrace
import Proofs.HMACSHA256.BorrowedNative
import Proofs.KzgChallenge.RISCVView

namespace Crypto.BlsFp2SignBit.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op loaded)
open Crypto.BlsFpCanonical.RISCV64 (savedReg)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)

abbrev EndState := CPU × Machine

open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_register restricted_scope restricted_read64 restricted_read8 restricted_exec restricted_read restricted_write)

set_option maxRecDepth 32768
set_option maxHeartbeats 9000000

structure AmbientInvocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  images : ∀ r : Image, loaded r.bytes (r.address base) cpu
  imageValid : ∀ r, (imageRegion base r).Valid
  executable : ∀ r : Image, cpu.mem.canExec (r.address base) (byteLength r.bytes + 2) = true
  imageAlign : ∀ r : Image, (r.address base).toNat % 2 = 0
  stackAlign : (cpu.reg 2#5).toNat % 16 = 0
  returnAlign : (cpu.reg 1#5).toNat % 2 = 0
  outputAlign : (outputRegion cpu).base.toNat % 8 = 0
  inputAlign : (inputRegion cpu).base.toNat % 8 = 0
  constantsAlign : (constantPool base).base.toNat % 8 = 0
  childConstantsAlign : (childPool base).base.toNat % 8 = 0
  stackRoom : 528 ≤ (cpu.reg 2#5).toNat
  stackValid : (stackRegion cpu).Valid
  inputValid : (inputRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  constantsValid : (constantPool base).Valid
  childConstantsValid : (childPool base).Valid
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  scopeSeparated : ∀ p, (scope base cpu).shared p → ¬(scope base cpu).exclusive p
  readInput : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (constantPool base).Contains p → cpu.mem.canRead p 1 = true
  readChildConstants : ∀ p, (childPool base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  lowCanonical : (readLimbs cpu.mem (coefficient cpu false).base).value < modulus
  highCanonical : (readLimbs cpu.mem (coefficient cpu true).base).value < modulus
  constants : readLimbs cpu.mem (constantPool base).base = modulusWords
  inverse : cpu.mem.read64 ((constantPool base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  childConstants : readLimbs cpu.mem (childPool base).base = modulusWords
  childInverse : cpu.mem.read64 ((childPool base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

structure AmbientInvocation.Environment {base : Addr} (c : AmbientInvocation base) extends Placement base (scope base c.cpu) where
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick s, EnvironmentAccess (scope base c.cpu) (event tick s)
  initial : StateAgrees reference c.cpu
  placement : ∀ r : Image, ChunkCodePlacement r.bytes (r.address base) c.cpu.mem
  countValid : ∀ (r : Image) tick s, s.mem.canExec (r.address base) (byteLength r.bytes + 2) = true →
    (schedule.advance tick s).canExec (r.address base) (byteLength r.bytes + 2) = true

structure AmbientResult {base : Addr} (c : AmbientInvocation base) (out : CPU) : Prop where
  word : out.mem.read64 (outputRegion c.cpu).base =
    reference (readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes
      (readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes
  status : out.reg 10#5 = 0#64
  pc : out.pc = c.cpu.reg 1#5
  sp : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (savedReg i) = c.cpu.reg (savedReg i)
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = c.cpu.reg r
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

private theorem restrict_byte_read {sc : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (held : sc.protected p) (granted : m.canRead p 1 = true) :
    (Crypto.BlsFp6Mul.RISCV64.restrictMem sc m).canRead p 1 = true := by
  have one : ∀ i < 1, sc.protected (p + BitVec.ofNat 64 i) := by
    intro i hi
    have eq : i = 0 := by omega
    subst i
    simpa using held
  exact (restricted_read one).trans granted

private theorem restrict_byte_write {sc : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (held : sc.exclusive p) (granted : m.canWrite p 1 = true) :
    (Crypto.BlsFp6Mul.RISCV64.restrictMem sc m).canWrite p 1 = true := by
  have one : ∀ i < 1, sc.exclusive (p + BitVec.ofNat 64 i) := by
    intro i hi
    have eq : i = 0 := by omega
    subst i
    simpa using held
  exact (restricted_write one).trans granted

private noncomputable def clipped {base : Addr} (c : AmbientInvocation base) : Invocation base := by
  let sc := scope base c.cpu
  refine {
    cpu := view sc c.cpu
    pc := c.pc
    images := ?_
    imageValid := c.imageValid
    executable := ?_
    imageAlign := c.imageAlign
    stackAlign := c.stackAlign
    returnAlign := c.returnAlign
    outputAlign := c.outputAlign
    inputAlign := c.inputAlign
    constantsAlign := c.constantsAlign
    childConstantsAlign := c.childConstantsAlign
    stackRoom := c.stackRoom
    stackValid := c.stackValid
    inputValid := c.inputValid
    outputValid := c.outputValid
    constantsValid := c.constantsValid
    childConstantsValid := c.childConstantsValid
    stackOutput := c.stackOutput
    scopeSeparated := c.scopeSeparated
    readInput := ?_
    readConstants := ?_
    readChildConstants := ?_
    readStack := ?_
    writeStack := ?_
    writeOutput := ?_
    lowCanonical := ?_
    highCanonical := ?_
    constants := ?_
    inverse := ?_
    childConstants := ?_
    childInverse := ?_
    permissions := restricted_scope sc c.cpu.mem }
  · intro r i hi
    change UInt8.ofBitVec ((view sc c.cpu).mem.read8 (r.address base + BitVec.ofNat 64 i)) = _
    rw [view_mem, restricted_read8]
    exact c.images r i hi
  · intro r
    rw [view_mem, restricted_exec (scope := sc) (m := c.cpu.mem) (by
      intro i valid
      exact .inl (.inl ⟨r, caller_region_contains_offset _ (c.imageValid r) _ valid⟩))]
    exact c.executable r
  · intro p h
    exact restrict_byte_read (.inl (.inr (.inr (.inl h)))) (c.readInput p h)
  · intro p h
    exact restrict_byte_read (.inl (.inr (.inl h))) (c.readConstants p h)
  · intro p h
    exact restrict_byte_read (.inl (.inr (.inr (.inr h)))) (c.readChildConstants p h)
  · intro p h
    exact restrict_byte_read (.inr (.inr h)) (c.readStack p h)
  · intro p h
    exact restrict_byte_write (.inr h) (c.writeStack p h)
  · intro p h
    exact restrict_byte_write (.inl h) (c.writeOutput p h)
  · simpa [coefficient, readLimbs, restricted_read64] using c.lowCanonical
  · simpa [coefficient, readLimbs, restricted_read64] using c.highCanonical
  · simpa [readLimbs, restricted_read64] using c.constants
  · simpa [restricted_read64] using c.inverse
  · simpa [readLimbs, restricted_read64] using c.childConstants
  · simpa [restricted_read64] using c.childInverse

private theorem clipped_cpu {base : Addr} (c : AmbientInvocation base) :
    (clipped c).cpu = view (scope base c.cpu) c.cpu := rfl

def AmbientSamePublic {base : Addr} (a b : AmbientInvocation base) : Prop :=
  SamePublic (clipped a) (clipped b)

private theorem LinkedRun.restore_ambient {base : Addr} {sc : BorrowScope} {s t : CPU} {events : List (List Access)}
    (run : LinkedRun base s events t) (actual : CPU) (same : s = view sc actual) :
    ∃ out, LinkedRun base actual events out ∧ t = view sc out ∧
      ∀ p, ¬sc.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction run generalizing actual with
  | done => exact ⟨actual, .done _, same, fun _ _ => rfl⟩
  | segment proof _ ih =>
    obtain ⟨mid, first, agreement, quiet⟩ := Crypto.Kzg.Challenge.RISCV64.restore_replay proof actual same
    obtain ⟨out, rest, compared, outside⟩ := ih mid agreement
    exact ⟨out, .segment first rest, compared, fun p away => (outside p away).trans (quiet p away)⟩

def SailExecution {base : Addr} (c : AmbientInvocation base) (env : c.Environment)
    (seen : List (List Access)) (out : EndState) : Prop :=
  OpSchedule polyInstruction Op.width Op.step Op.accesses env.schedule 0 env.reference c.cpu seen out.2 out.1 ∧
    StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.reference out.2

attribute [local irreducible] finished

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem run_call {base : Addr} (c : AmbientInvocation base) (env : c.Environment) :
    ∃ out s t a b p l q r, Path (clipped c) s t a b p l q r ∧ SailExecution c env (events (clipped c) s a b p l q r) out ∧
      (events (clipped c) s a b p l q r).length ≤ stepBound ∧ AmbientResult c out.1 ∧
      Allowed (scope base c.cpu) (events (clipped c) s a b p l q r) := by
  obtain ⟨s, t, a, b, p, l, q, r, path⟩ := native_path (clipped c)
  have allowed : Allowed (scope base c.cpu) _ := path.replay.allowed (clipped c).permissions
  obtain ⟨serial, restored, projected, outside⟩ := path.replay.restore_ambient c.cpu (clipped_cpu c)
  let start : ScheduleState env.toPlacement c.cpu c.cpu env.reference :=
    ⟨BorrowAgreement.refl _ _, env.initial, fun _ _ => rfl,
      fun i => ⟨c.images i, env.placement i, fun off inside =>
        .inl (.inl ⟨i, caller_region_contains_offset _ (c.imageValid i) off (by change off < byteLength i.bytes + 2; omega)⟩), env.countValid i⟩⟩
  obtain ⟨out, m, executed, last⟩ := restored.to_sail start allowed 0
  have word : out.mem.read64 (outputRegion c.cpu).base = serial.mem.read64 (outputRegion c.cpu).base := by
    apply read64_eq_of_cells
    intro i
    exact (last.agrees.memory _ (.inr (.inl (caller_region_contains_offset _ c.outputValid i.val i.isLt)))).symm
  have reg (r : Reg) : out.reg r = serial.reg r := by simp only [CPU.reg, last.agrees.registers]
  have projection (r : Reg) : (finished t).reg r = serial.reg r := by
    rw [projected, view_register]
  have pc : (finished t).pc = serial.pc := by rw [projected]; rfl
  refine ⟨(out, m), s, t, a, b, p, l, q, r, path, ⟨executed, last.native, last.system⟩, path.length_le, ?_, allowed⟩
  refine ⟨?_, (reg _).trans ((projection _).symm.trans path.result.status), ?_,
    (reg _).trans ((projection _).symm.trans path.result.sp),
    fun i => (reg _).trans ((projection _).symm.trans (path.result.saved i)),
    fun r h => (reg _).trans ((projection _).symm.trans (path.fixed r h)), ?_⟩
  · rw [word]
    simpa [projected, clipped_cpu, restricted_read64, readLimbs, coefficient, inputRegion, outputRegion] using path.result.word
  · exact last.agrees.pc.symm.trans (pc.symm.trans path.result.pc)
  · exact fun p held away => (last.agrees.memory p held).symm.trans (outside p away)

def specification : BorrowedNative where
  State := EndState
  Event := List Access
  Call := AmbientInvocation
  Environment := AmbientInvocation.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env tick s := env.event tick s.1
  permittedEnvironment env tick s := env.permitted tick s.1
  result := fun c out => AmbientResult c out.1
  stepBound := fun _ => stepBound
  scheduled := fun c env seen out => SailExecution c env seen out
  costed := fun c env profile seen out cost => SailExecution c env seen out ∧ cost = (seen.map profile).sum
  samePublic := AmbientSamePublic

namespace bls_fp2_sign_bit

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, s, t, a, b, p, l, q, r, _, executed, bound, result, allowed⟩ := run_call c env
    refine ⟨out, _, executed, bound, result, ?_⟩
    intro seen here access member
    obtain ⟨actual, checked, rfl⟩ := List.mem_map.mp member
    exact allowed seen here actual checked
  · intro base a b envA envB same profile
    obtain ⟨outA, _, _, _, _, _, _, _, _, left, runA, _, _, _⟩ := run_call a envA
    obtain ⟨outB, _, _, _, _, _, _, _, _, right, runB, _, _, _⟩ := run_call b envB
    rw [← public_trace (a := clipped a) (b := clipped b) same left right] at runB
    exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_fp2_sign_bit
end Crypto.BlsFp2SignBit.RISCV64.StandardCall
