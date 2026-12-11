import Reference.KzgFrSubEthLib
import Proofs.KzgFrNeg.ARM64Schedule
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.KzgFrSub.Limbs
import Proofs.KzgFrSub.ARMTrace
import Proofs.ARM64.ImportedABI
import Proofs.Poly1305.ARM64Scheduling
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Kzg.FrSub.ARM64


open Crypto.P256.ModAdd
open Crypto.P256.ModAdd.ARM64 (ReadBlock readLimbs wordAt writeLimbs)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64 restricted_scope)
open Crypto.BlsFp12Mul.ARM64 (code_view restrict_byte_read restrict_byte_write)
open Crypto.KzgFrNeg.ARM64 (scheduleOwned)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine_permitted routineImage checkStraightLine fragment_replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters decoded_register_frame nativeSaved)
open EthLib.Base.ByteOrder (ofLE toLE)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verified_code : code.length = 24 ∧ checkStraightLine program 0 code = true := by decide +kernel

def resultRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x2, 32⟩
def leftRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 32⟩
def rightRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 32⟩
def modulusRegion (base : Word) : Region := ⟨base + BitVec.ofNat 64 arm64ModulusOffset, 32⟩
def programRegion (base : Word) : Region := ⟨base, 96⟩

def scopeAt (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (programRegion base).Contains p ∨
    (leftRegion s).Contains p ∨ (rightRegion s).Contains p ∨ (modulusRegion base).Contains p
  exclusive p := (resultRegion s).Contains p

abbrev encodeLimbs (words : Words) : NumberBytes := toLE 32 words.value

structure Readable (r : Region) (m : Arm64.Memory) : Prop where
  valid : r.Valid
  read : ∀ p, r.Contains p → m.canRead p 1 = true

structure Invocation (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  codeLoaded : (program base).CodeLoaded cpu.mem
  codeValid : (programRegion base).Valid
  alignedStack : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  resultAligned : (cpu.readReg64 .x2).toNat % 8 = 0
  leftAligned : (cpu.readReg64 .x0).toNat % 8 = 0
  rightAligned : (cpu.readReg64 .x1).toNat % 8 = 0
  modulusAligned : (modulusRegion base).base.toNat % 8 = 0
  left : Readable (leftRegion cpu) cpu.mem
  right : Readable (rightRegion cpu) cpu.mem
  constants : Readable (modulusRegion base) cpu.mem
  constantsMatch : readLimbs cpu.mem (modulusRegion base).base = modulusWords
  resultValid : (resultRegion cpu).Valid
  resultCode : (resultRegion cpu).Disjoint (programRegion base)
  resultModulus : (resultRegion cpu).Disjoint (modulusRegion base)
  writable : ∀ p, (resultRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  separateLeft : (resultRegion cpu).Disjoint (leftRegion cpu)
  separateRight : (resultRegion cpu).Disjoint (rightRegion cpu)
  leftBound : (readLimbs cpu.mem (cpu.readReg64 .x0)).value < modulus
  rightBound : (readLimbs cpu.mem (cpu.readReg64 .x1)).value < modulus

def Invocation.Environment {base : Word} (call : Invocation base) :=
  BorrowEnvironment (scopeAt base call.cpu) (fun _ => True)

private theorem readable_block {r : Region} {m : Arm64.Memory} (size : 32 ≤ r.bytes)
    (h : Readable r m) : ReadBlock m r.base := by
  have each (off : Nat) (fit : off + 8 ≤ 32) : m.canRead (r.base + BitVec.ofNat 64 off) 8 = true :=
    caller_region_read _ _ h.valid h.read off 8 (Nat.le_trans fit size)
  exact ⟨by simpa using each 0 (by decide), each 8 (by decide), each 16 (by decide), each 24 (by decide)⟩

private theorem Invocation.access {base : Word} (call : Invocation base) : Operands call.cpu := by
  have write (off : Nat) (fit : off + 8 ≤ 32) :
      call.cpu.mem.canWrite (call.cpu.readReg64 .x2 + BitVec.ofNat 64 off) 8 = true :=
    caller_region_write _ _ call.resultValid call.writable off 8 fit
  have pool : constantAddr call.cpu = (modulusRegion base).base := by
    simp [constantAddr, modulusRegion, call.pc]
  exact ⟨readable_block (by change 32 ≤ 32; exact Nat.le_refl _) call.left,
    readable_block (by change 32 ≤ 32; exact Nat.le_refl _) call.right,
    by rw [pool]; exact readable_block (by change 32 ≤ 32; exact Nat.le_refl _) call.constants,
    by rw [pool]; exact call.constantsMatch,
    ⟨by simpa using write 0 (by decide), write 8 (by decide), write 16 (by decide), write 24 (by decide)⟩⟩

def resultOf {base : Word} (call : Invocation base) : NumberBytes :=
  let s := call.cpu
  toLE 32 (reference (encodeLimbs (readLimbs s.mem (s.readReg64 .x0)))
    (encodeLimbs (readLimbs s.mem (s.readReg64 .x1))))

structure Result {base : Word} (call : Invocation base) (out : Arm64.State) : Prop where
  status : out.readReg64 .x0 = 0
  bytes : encodeLimbs (readLimbs out.mem (call.cpu.readReg64 .x2)) = resultOf call
  decoded : FrInverse.decode (encodeLimbs (readLimbs out.mem (call.cpu.readReg64 .x2))) =
    FrInverse.decode (encodeLimbs (readLimbs call.cpu.mem (call.cpu.readReg64 .x0))) -
      FrInverse.decode (encodeLimbs (readLimbs call.cpu.mem (call.cpu.readReg64 .x1)))
  returns : out.pc = call.cpu.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI call.cpu out
  frame : ∀ p, (scopeAt base call.cpu).protected p → ¬(resultRegion call.cpu).Contains p →
    out.mem.cells p = call.cpu.mem.cells p

private theorem result_held {base : Word} (call : Invocation base) (limb : Fin 4) (j : Fin 8) :
    (scopeAt base call.cpu).protected
      (call.cpu.readReg64 .x2 + BitVec.ofNat 64 (8 * limb.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ call.resultValid _ (by
    change 8 * limb.val + j.val < 32
    have := limb.isLt
    have := j.isLt
    omega)

private theorem words_eq {a b : Words} (h0 : a.low = b.low)
    (h1 : a.midLow = b.midLow) (h2 : a.midHigh = b.midHigh) (h3 : a.high = b.high) :
    a = b := by
  cases a
  cases b
  simp_all

private def SerialResult (s done : Arm64.State) : Prop :=
  done.mem = writeLimbs s.mem (s.readReg64 .x2) (subtractResidues
    (readLimbs s.mem (s.readReg64 .x0)) (readLimbs s.mem (s.readReg64 .x1))
    modulusWords) ∧
  done.status = s.status ∧ done.pc = s.readReg64 .lr ∧ done.sp = s.sp ∧ done.readReg64 .x0 = 0

private def expectedLimbs (s : Arm64.State) : Words :=
  subtractResidues (readLimbs s.mem (s.readReg64 .x0)) (readLimbs s.mem (s.readReg64 .x1)) modulusWords

attribute [local irreducible] subtractResidues

set_option maxRecDepth 8192 in
private theorem read_result_words {base : Word} (call : Invocation base) {done out : Arm64.State}
    (words : Words) (memory : done.mem = writeLimbs call.cpu.mem (call.cpu.readReg64 .x2) words)
    (cells : SameCellsOn (scopeAt base call.cpu).protected done.mem out.mem) :
    readLimbs out.mem (call.cpu.readReg64 .x2) = words := by
  let s := call.cpu
  have word (i : Fin 4) :
      out.mem.read64 (s.readReg64 .x2 + BitVec.ofNat 64 (8 * i.val)) =
        wordAt words i.val := by
    rw [read64_eq_of_cells _ (fun j => (cells _ (result_held call i j)).symm),
      memory, writeLimbs, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  apply words_eq
  · simpa [readLimbs, wordAt] using word 0
  · simpa [readLimbs, wordAt] using word 1
  · simpa [readLimbs, wordAt] using word 2
  · simpa [readLimbs, wordAt] using word 3

private theorem serial_limbs {base : Word} (call : Invocation base) {done out : Arm64.State}
    (effect : SerialResult call.cpu done)
    (cells : SameCellsOn (scopeAt base call.cpu).protected done.mem out.mem) :
    readLimbs out.mem (call.cpu.readReg64 .x2) = expectedLimbs call.cpu :=
  read_result_words call (expectedLimbs call.cpu) effect.1 cells

private theorem expected_output {base : Word} (call : Invocation base) :
    encodeLimbs (expectedLimbs call.cpu) = resultOf call :=
  (residues_reference _ _ call.leftBound call.rightBound).trans (reference_bytes _ _ (by
    have fit : (readLimbs call.cpu.mem (call.cpu.readReg64 .x1)).value < 256 ^ 32 := (readLimbs _ _).value_lt
    rw [EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt fit]
    exact call.rightBound))

set_option maxRecDepth 8192 in
private theorem result_from_serial {base : Word} (call : Invocation base)
    {done out : Arm64.State} (effect : SerialResult call.cpu done)
    (preserved : Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved call.cpu done)
    (cpu : CPUProjection done = CPUProjection out)
    (cells : SameCellsOn (scopeAt base call.cpu).protected done.mem out.mem) : Result call out := by
  have memory := effect.1
  have reg (r : Arm64.Reg) : out.readReg64 r = done.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun t : Arm64.State => t.readReg64 r) cpu).symm
  have bytes := (congrArg encodeLimbs (serial_limbs call effect cells)).trans (expected_output call)
  refine ⟨(reg .x0).trans effect.2.2.2.2, bytes, decode_of_raw_result ?_ bytes, ?_, ?_, ?_, ?_⟩
  · have fit : (readLimbs call.cpu.mem (call.cpu.readReg64 .x1)).value < 256 ^ 32 := (readLimbs _ _).value_lt
    rw [EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt fit]
    exact call.rightBound
  · exact (congrArg Arm64.State.pc cpu).symm.trans effect.2.2.1
  · exact (congrArg Arm64.State.status cpu).symm.trans (effect.2.1.trans call.live)
  · refine ⟨?_, (congrArg Arm64.State.sp cpu).symm.trans effect.2.2.2.1,
      (congrArg Arm64.State.vregs cpu).symm.trans preserved.vectors,
      (congrArg Arm64.State.fpsr cpu).symm.trans preserved.fpsr,
      (congrArg Arm64.State.tpidrEl0 cpu).symm.trans preserved.threadPointer⟩
    funext i
    unfold nonvolatile
    exact (reg _).trans (preserved.regs _ (by simp [nativeSaved, BitVec.toNat_ofNat]; omega))
  · intro p held outside
    exact (cells p held).symm.trans (by
      rw [memory, writeLimbs]
      apply writeWords_outside
      exact caller_outside_delta _ call.resultValid p outside)

private theorem serial_result {base : Word} (call : Invocation base) :
    SerialResult call.cpu (execute call.cpu) := serial_effect call.cpu call.access

private theorem native_path {base : Word} (call : Invocation base) :
    ∃ events, Replay (program base) call.cpu code events (execute call.cpu) := by
  have entry : call.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using call.pc
  exact fragment_replay verified_code.2 entry call.codeLoaded ((serial_result call).2.1.trans call.live)

private noncomputable def borrowedCPU {base : Word} (call : Invocation base) : Arm64.State :=
  {call.cpu with mem := restrictMem (scopeAt base call.cpu) call.cpu.mem}

private theorem borrowed_words {base : Word} (call : Invocation base) (p : Word) :
    readLimbs (borrowedCPU call).mem p = readLimbs call.cpu.mem p := by
  simp only [borrowedCPU, readLimbs, restricted_read64]

private theorem borrowed_code {base : Word} (call : Invocation base) :
    (program base).CodeLoaded (borrowedCPU call).mem := by
  refine code_view call.codeLoaded ?_
  intro i hi
  have n : (program base).code.length = 96 := by
    change (program 0).code.length = 96
    decide +kernel
  rw [n] at hi
  exact .inl (.inl (caller_region_contains_offset _ call.codeValid i hi))

private noncomputable def borrowedCall {base : Word} (call : Invocation base) : Invocation base where
  cpu := borrowedCPU call
  pc := call.pc
  live := call.live
  codeLoaded := borrowed_code call
  codeValid := call.codeValid
  alignedStack := call.alignedStack
  alignedReturn := call.alignedReturn
  resultAligned := call.resultAligned
  leftAligned := call.leftAligned
  rightAligned := call.rightAligned
  modulusAligned := call.modulusAligned
  left := ⟨call.left.valid, fun p h => restrict_byte_read (.inl (.inr (.inl h))) (call.left.read p h)⟩
  right := ⟨call.right.valid, fun p h => restrict_byte_read (.inl (.inr (.inr (.inl h)))) (call.right.read p h)⟩
  constants := ⟨call.constants.valid, fun p h =>
    restrict_byte_read (.inl (.inr (.inr (.inr h)))) (call.constants.read p h)⟩
  constantsMatch := (borrowed_words call _).trans call.constantsMatch
  resultValid := call.resultValid
  resultCode := call.resultCode
  resultModulus := call.resultModulus
  writable p h := restrict_byte_write h (call.writable p h)
  separateLeft := call.separateLeft
  separateRight := call.separateRight
  leftBound := by
    change (readLimbs (borrowedCPU call).mem (call.cpu.readReg64 .x0)).value < modulus
    rw [borrowed_words]
    exact call.leftBound
  rightBound := by
    change (readLimbs (borrowedCPU call).mem (call.cpu.readReg64 .x1)).value < modulus
    rw [borrowed_words]
    exact call.rightBound

private theorem serial_registers (s : Arm64.State) :
    Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved s (execute s) :=
  decoded_register_frame nativeSaved code s (by decide +kernel)

attribute [local irreducible] execute

private theorem scheduled {base : Word} (call : Invocation base) (env : call.Environment) :
    ∃ out events, Replay (program base) call.cpu code events (execute call.cpu) ∧
      ScheduledExecution (program base) env 0 call.cpu events out ∧ events.length ≤ 24 ∧
      Result call out ∧ ∀ e ∈ events, CallAccess (scopeAt base call.cpu) (observedAccessEvent e) := by
  obtain ⟨events, path⟩ := native_path call
  have allowed := checkStraightLine_permitted verified_code.2
  obtain ⟨viewEvents, view⟩ := native_path (borrowedCall call)
  have same : PublicRegisters (publicArgs false) call.cpu (borrowedCPU call) :=
    ⟨rfl, rfl, fun _ _ => rfl⟩
  have owned : ∀ e ∈ events, CallAccess (scopeAt base call.cpu) (observedAccessEvent e) := by
    rw [public_trace path view same]
    have scope := restricted_scope (scopeAt base call.cpu) call.cpu.mem
    exact view.borrowed_accesses allowed ⟨scope.read, scope.exec, scope.write⟩
  obtain ⟨out, schedule, cpu, cells⟩ := scheduleOwned path allowed env owned 0 call.cpu rfl (fun _ _ => rfl)
  have result := result_from_serial call (serial_result call) (serial_registers call.cpu) cpu cells
  exact ⟨out, events, path, schedule, by rw [path.event_count, verified_code.1], result, owned⟩

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} call => scopeAt base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound _ := 24
  scheduled := fun {base} call env events out => ScheduledExecution (program base) env 0 call.cpu events out
  costed := fun {base} call env profile events out cost =>
    ScheduledExecution (program base) env 0 call.cpu events out ∧ cost = (events.map profile).sum
  samePublic a b := PublicRegisters (publicArgs false) a.cpu b.cpu

theorem equal_of_extent : Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduled call env
    exact ⟨out, events, native, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := scheduled a envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := scheduled b envB
    rw [← public_trace runA runB same] at scheduledB
    exact ⟨outA, outB, eventsA, (eventsA.map profile).sum, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

namespace kzg_fr_sub

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := equal_of_extent

end kzg_fr_sub
end Crypto.Kzg.FrSub.ARM64

#print axioms Crypto.Kzg.FrSub.ARM64.kzg_fr_sub.equal
