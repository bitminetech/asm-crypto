import Proofs.P256ModMul.ARMSerial
import Proofs.P256ModMul.ARMTrace
import Proofs.ARM64.ImportedABI
import Proofs.Poly1305.ARM64Scheduling
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.P256.ModMul.ARM64


open Crypto.P256.ModAdd
open Crypto.P256.ModAdd.ARM64 (ReadBlock readLimbs wordAt writeLimbs)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine_permitted routineImage checkStraightLine fragment_replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters decoded_register_frame nativeSaved)
open EthLib.Base.ByteOrder (ofLE toLE)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem verified_code : code.length = 218 ∧ checkStraightLine program 0 code = true := by decide +kernel

def resultRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 32⟩
def leftRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 32⟩
def rightRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x2, 32⟩
def modulusRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x3, 40⟩
def programRegion (base : Word) : Region := ⟨base, 872⟩

def scopeAt (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (programRegion base).Contains p ∨
    (((leftRegion s).Contains p ∨ (rightRegion s).Contains p ∨ (modulusRegion s).Contains p) ∧
      ¬(resultRegion s).Contains p)
  exclusive p := (resultRegion s).Contains p

abbrev encodeLimbs (words : Words) : NumberBytes := toLE 32 words.value

structure Readable (r : Region) (m : Arm64.Memory) : Prop where
  valid : r.Valid
  read : ∀ p, r.Contains p → m.canRead p 1 = true

structure Invocation (base : Word) (requireReducedLeft : Bool := true) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  codeLoaded : (program base).CodeLoaded cpu.mem
  codeValid : (programRegion base).Valid
  alignedStack : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  resultAligned : (cpu.readReg64 .x0).toNat % 8 = 0
  leftAligned : (cpu.readReg64 .x1).toNat % 8 = 0
  rightAligned : (cpu.readReg64 .x2).toNat % 8 = 0
  modulusAligned : (modulusRegion cpu).base.toNat % 8 = 0
  left : Readable (leftRegion cpu) cpu.mem
  right : Readable (rightRegion cpu) cpu.mem
  constants : Readable (modulusRegion cpu) cpu.mem
  inverseValid : Modulus (readLimbs cpu.mem (cpu.readReg64 .x3)).value (inverse cpu)
  resultValid : (resultRegion cpu).Valid
  resultCode : (resultRegion cpu).Disjoint (programRegion base)
  writable : ∀ p, (resultRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem
  leftBound : requireReducedLeft = true → (readLimbs cpu.mem (cpu.readReg64 .x1)).value < (readLimbs cpu.mem (cpu.readReg64 .x3)).value
  rightBound : (readLimbs cpu.mem (cpu.readReg64 .x2)).value < (readLimbs cpu.mem (cpu.readReg64 .x3)).value

def Invocation.Environment {requireReducedLeft : Bool} {base : Word} (call : Invocation base requireReducedLeft) :=
  BorrowEnvironment (scopeAt base call.cpu) (fun _ => True)

private theorem readable_block {r : Region} {m : Arm64.Memory} (size : 32 ≤ r.bytes)
    (h : Readable r m) : ReadBlock m r.base := by
  have each (off : Nat) (fit : off + 8 ≤ 32) : m.canRead (r.base + BitVec.ofNat 64 off) 8 = true :=
    caller_region_read _ _ h.valid h.read off 8 (Nat.le_trans fit size)
  exact ⟨by simpa using each 0 (by decide), each 8 (by decide), each 16 (by decide), each 24 (by decide)⟩

private theorem Invocation.access {requireReducedLeft : Bool} {base : Word} (call : Invocation base requireReducedLeft) : Operands call.cpu := by
  have write (off : Nat) (fit : off + 8 ≤ 32) :
      call.cpu.mem.canWrite (call.cpu.readReg64 .x0 + BitVec.ofNat 64 off) 8 = true :=
    caller_region_write _ _ call.resultValid call.writable off 8 fit
  exact ⟨readable_block (by change 32 ≤ 32; decide) call.left,
    readable_block (by change 32 ≤ 32; decide) call.right,
    readable_block (by change 32 ≤ 40; decide) call.constants,
    caller_region_read _ _ call.constants.valid call.constants.read 32 8 (by change 40 ≤ 40; decide),
    call.inverseValid,
    ⟨by simpa using write 0 (by decide), write 8 (by decide), write 16 (by decide), write 24 (by decide)⟩,
    call.rightBound⟩

def resultOf {requireReducedLeft : Bool} {base : Word} (call : Invocation base requireReducedLeft) : NumberBytes :=
  let s := call.cpu
  referenceBytes (encodeLimbs (readLimbs s.mem (s.readReg64 .x3)))
    (encodeLimbs (readLimbs s.mem (s.readReg64 .x1))) (encodeLimbs (readLimbs s.mem (s.readReg64 .x2)))

structure Result {requireReducedLeft : Bool} {base : Word} (call : Invocation base requireReducedLeft) (out : Arm64.State) : Prop where
  bytes : encodeLimbs (readLimbs out.mem (call.cpu.readReg64 .x0)) = resultOf call
  returns : out.pc = call.cpu.readReg64 .lr
  status : out.status = .Running
  abi : ModeledCPUABI call.cpu out
  frame : ∀ p, (scopeAt base call.cpu).protected p → ¬(resultRegion call.cpu).Contains p →
    out.mem.cells p = call.cpu.mem.cells p

private theorem result_held {requireReducedLeft : Bool} {base : Word} (call : Invocation base requireReducedLeft) (limb : Fin 4) (j : Fin 8) :
    (scopeAt base call.cpu).protected
      (call.cpu.readReg64 .x0 + BitVec.ofNat 64 (8 * limb.val) + BitVec.ofNat 64 j.val) := by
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

def execute (s : Arm64.State) : Arm64.State := runDecoded code s

private def SerialResult (s done : Arm64.State) : Prop :=
  ∃ words : Words, done.mem = writeLimbs s.mem (s.readReg64 .x0) words ∧
    encodeLimbs words = referenceBytes (encodeLimbs (readLimbs s.mem (s.readReg64 .x3)))
      (encodeLimbs (readLimbs s.mem (s.readReg64 .x1))) (encodeLimbs (readLimbs s.mem (s.readReg64 .x2))) ∧
    done.pc = s.readReg64 .lr ∧ done.status = s.status

set_option maxRecDepth 8192 in
private theorem read_result_words {requireReducedLeft : Bool} {base : Word} (call : Invocation base requireReducedLeft) {done out : Arm64.State}
    (words : Words) (memory : done.mem = writeLimbs call.cpu.mem (call.cpu.readReg64 .x0) words)
    (cells : SameCellsOn (scopeAt base call.cpu).protected done.mem out.mem) :
    readLimbs out.mem (call.cpu.readReg64 .x0) = words := by
  let s := call.cpu
  have word (i : Fin 4) :
      out.mem.read64 (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) =
        wordAt words i.val := by
    rw [read64_eq_of_cells _ (fun j => (cells _ (result_held call i j)).symm),
      memory, writeLimbs, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  apply words_eq
  · simpa [readLimbs, wordAt] using word 0
  · simpa [readLimbs, wordAt] using word 1
  · simpa [readLimbs, wordAt] using word 2
  · simpa [readLimbs, wordAt] using word 3

set_option maxRecDepth 8192 in
private theorem result_from_serial {requireReducedLeft : Bool} {base : Word} (call : Invocation base requireReducedLeft)
    {done out : Arm64.State} (effect : SerialResult call.cpu done)
    (preserved : Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved call.cpu done)
    (stack : done.sp = call.cpu.sp) (cpu : CPUProjection done = CPUProjection out)
    (cells : SameCellsOn (scopeAt base call.cpu).protected done.mem out.mem) : Result call out := by
  obtain ⟨words, memory, bytes, returns, status⟩ := effect
  have reg (r : Arm64.Reg) : out.readReg64 r = done.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun t : Arm64.State => t.readReg64 r) cpu).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg encodeLimbs (read_result_words call words memory cells)).trans bytes
  · exact (congrArg Arm64.State.pc cpu).symm.trans returns
  · exact (congrArg Arm64.State.status cpu).symm.trans (status.trans call.live)
  · refine ⟨?_, (congrArg Arm64.State.sp cpu).symm.trans stack,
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

private theorem serial_result {requireReducedLeft : Bool} {base : Word} (call : Invocation base requireReducedLeft) :
    SerialResult call.cpu (execute call.cpu) := serial_effect call.cpu call.access

private theorem native_path {requireReducedLeft : Bool} {base : Word} (call : Invocation base requireReducedLeft) :
    ∃ events, Replay (program base) call.cpu code events (execute call.cpu) := by
  have entry : call.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using call.pc
  obtain ⟨_, _, _, _, status⟩ := serial_result call
  exact fragment_replay verified_code.2 entry call.codeLoaded (status.trans call.live)

set_option maxRecDepth 32768 in
private theorem serial_registers (s : Arm64.State) :
    Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved s (execute s) :=
  decoded_register_frame nativeSaved code s (by decide +kernel)

private theorem serial_stack (s : Arm64.State) : (execute s).sp = s.sp := stack_preserved s

attribute [local irreducible] execute

private theorem scheduled {requireReducedLeft : Bool} {base : Word} (call : Invocation base requireReducedLeft) (env : call.Environment) :
    ∃ out events, Replay (program base) call.cpu code events (execute call.cpu) ∧
      ScheduledExecution (program base) env 0 call.cpu events out ∧ events.length ≤ 218 ∧
      Result call out ∧ ∀ e ∈ events, CallAccess (scopeAt base call.cpu) (observedAccessEvent e) := by
  obtain ⟨events, path⟩ := native_path call
  have allowed := checkStraightLine_permitted verified_code.2
  obtain ⟨out, schedule, cpu, cells⟩ := path.scheduled allowed env call.permissions 0 call.cpu rfl (fun _ _ => rfl)
  have result := result_from_serial call (serial_result call) (serial_registers call.cpu) (serial_stack call.cpu) cpu cells
  exact ⟨out, events, path, schedule, by rw [path.event_count, verified_code.1], result,
    path.borrowed_accesses allowed call.permissions⟩

def specificationFor (requireReducedLeft : Bool) : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := fun base => Invocation base requireReducedLeft
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => scopeAt base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound _ := 218
  scheduled := fun {base} call env events out => ScheduledExecution (program base) env 0 call.cpu events out
  costed := fun {base} call env _ events out cost =>
    ScheduledExecution (program base) env 0 call.cpu events out ∧ cost = events.length
  samePublic a b := PublicRegisters publicArgs a.cpu b.cpu

theorem equal_for (requireReducedLeft : Bool) : Stateless.Equal (specificationFor requireReducedLeft).requirements := by
  refine (specificationFor requireReducedLeft).equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduled call env
    exact ⟨out, events, native, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := scheduled a envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := scheduled b envB
    rw [← public_trace runA runB same] at scheduledB
    exact ⟨outA, outB, eventsA, eventsA.length, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

def specification := specificationFor true

theorem equal_of_extent : Stateless.Equal specification.requirements := equal_for true

namespace p256_mod_mul

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := equal_of_extent

end p256_mod_mul
end Crypto.P256.ModMul.ARM64

#print axioms Crypto.P256.ModMul.ARM64.p256_mod_mul.equal
