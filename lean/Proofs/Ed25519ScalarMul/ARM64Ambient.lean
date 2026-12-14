import Proofs.Ed25519ScalarMul.ModulusLayout
import Proofs.Ed25519ScalarMul.ARM64Equal
import Proofs.Ed25519FeMul.ARM64AmbientSchedule
import Proofs.ARM64.ImportedABI
import Proofs.Poly1305.ARM64Scheduling
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.ScalarMul.ARM64.Standard

variable [layout : ModulusLayout]

open Crypto.Ed25519.ScalarMul.ARM64
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_scoped code_view restrict_byte_read restrict_byte_write)


open Crypto.P256.ModAdd
open Crypto.P256.ModMul (Modulus referenceBytes)
open Crypto.P256.ModMul.ARM64 (Operands inverse publicArgs)
open Crypto.P256.ModAdd.ARM64 (ReadBlock readLimbs wordAt writeLimbs)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine_permitted routineImage checkStraightLine fragment_replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters decoded_register_frame nativeSaved)
open EthLib.Base.ByteOrder (ofLE toLE)

def resultRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x3, 32⟩
def leftRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 32⟩
def rightRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 32⟩
def modulusRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x2, layout.bytes⟩
def programRegion (base : Word) : Region := ⟨base, 896⟩

def scopeAt (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (programRegion base).Contains p ∨
    (leftRegion s).Contains p ∨ (rightRegion s).Contains p ∨ (modulusRegion s).Contains p
  exclusive p := (resultRegion s).Contains p

abbrev encodeLimbs (words : Words) : Crypto.P256.ModMul.NumberBytes := toLE 32 words.value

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
  resultAligned : (cpu.readReg64 .x3).toNat % 8 = 0
  leftAligned : (cpu.readReg64 .x0).toNat % 8 = 0
  rightAligned : (cpu.readReg64 .x1).toNat % 8 = 0
  modulusAligned : (modulusRegion cpu).base.toNat % 8 = 0
  left : Readable (leftRegion cpu) cpu.mem
  right : Readable (rightRegion cpu) cpu.mem
  constants : Readable (modulusRegion cpu) cpu.mem
  inverseValid : Modulus (readLimbs cpu.mem (cpu.readReg64 .x2)).value
    (cpu.mem.read64 (cpu.readReg64 .x2 + 32#64)).toNat
  resultValid : (resultRegion cpu).Valid
  resultLeft : (resultRegion cpu).Disjoint (leftRegion cpu)
  resultRight : (resultRegion cpu).Disjoint (rightRegion cpu)
  resultConstants : (resultRegion cpu).Disjoint (modulusRegion cpu)
  resultCode : (resultRegion cpu).Disjoint (programRegion base)
  writable : ∀ p, (resultRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  rightBound : (readLimbs cpu.mem (cpu.readReg64 .x1)).value < (readLimbs cpu.mem (cpu.readReg64 .x2)).value

def Invocation.Environment {base : Word} (call : Invocation base) :=
  BorrowEnvironment (scopeAt base call.cpu) (fun _ => True)

private theorem readable_block {r : Region} {m : Arm64.Memory} (size : 32 ≤ r.bytes)
    (h : Readable r m) : ReadBlock m r.base := by
  have each (off : Nat) (fit : off + 8 ≤ 32) : m.canRead (r.base + BitVec.ofNat 64 off) 8 = true :=
    caller_region_read _ _ h.valid h.read off 8 (Nat.le_trans fit size)
  exact ⟨by simpa using each 0 (by decide), each 8 (by decide), each 16 (by decide), each 24 (by decide)⟩

private theorem Invocation.access {base : Word} (call : Invocation base) : Operands (reordered call.cpu) := by
  obtain ⟨dest, lhs, rhs, modulus, memory, _, _⟩ := reorder_effect call.cpu
  have write (off : Nat) (fit : off + 8 ≤ 32) :
      call.cpu.mem.canWrite (call.cpu.readReg64 .x3 + BitVec.ofNat 64 off) 8 = true :=
    caller_region_write _ _ call.resultValid call.writable off 8 fit
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [memory, lhs]
    exact readable_block (by change 32 ≤ 32; decide) call.left
  · rw [memory, rhs]
    exact readable_block (by change 32 ≤ 32; decide) call.right
  · rw [memory, modulus]
    exact readable_block (Nat.le_trans (by decide : 32 ≤ 40) layout.hasInverse) call.constants
  · rw [memory, modulus]
    exact caller_region_read _ _ call.constants.valid call.constants.read 32 8 layout.hasInverse
  · unfold inverse
    rw [memory, modulus]
    exact call.inverseValid
  · rw [memory, dest]
    exact ⟨by simpa using write 0 (by decide), write 8 (by decide), write 16 (by decide), write 24 (by decide)⟩
  · rw [memory, rhs, modulus]
    exact call.rightBound

def resultOf {base : Word} (call : Invocation base) : Crypto.P256.ModMul.NumberBytes :=
  let s := call.cpu
  Crypto.P256.ModMul.referenceBytes (encodeLimbs (readLimbs s.mem (s.readReg64 .x2)))
    (encodeLimbs (readLimbs s.mem (s.readReg64 .x0))) (encodeLimbs (readLimbs s.mem (s.readReg64 .x1)))

structure Result {base : Word} (call : Invocation base) (out : Arm64.State) : Prop where
  bytes : encodeLimbs (readLimbs out.mem (call.cpu.readReg64 .x3)) = resultOf call
  returns : out.pc = call.cpu.readReg64 .lr
  status : out.status = .Running
  returnCode : out.readReg64 .x0 = 0
  abi : ModeledCPUABI call.cpu out
  frame : ∀ p, (scopeAt base call.cpu).protected p → ¬(resultRegion call.cpu).Contains p →
    out.mem.cells p = call.cpu.mem.cells p

private theorem result_held {base : Word} (call : Invocation base) (limb : Fin 4) (j : Fin 8) :
    (scopeAt base call.cpu).protected
      (call.cpu.readReg64 .x3 + BitVec.ofNat 64 (8 * limb.val) + BitVec.ofNat 64 j.val) := by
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

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem read_result_words {base : Word} (call : Invocation base) {done out : Arm64.State}
    (words : Words) (memory : done.mem = writeLimbs call.cpu.mem (call.cpu.readReg64 .x3) words)
    (cells : SameCellsOn (scopeAt base call.cpu).protected done.mem out.mem) :
    readLimbs out.mem (call.cpu.readReg64 .x3) = words := by
  let s := call.cpu
  have word (i : Fin 4) :
      out.mem.read64 (s.readReg64 .x3 + BitVec.ofNat 64 (8 * i.val)) =
        wordAt words i.val := by
    rw [read64_eq_of_cells _ (fun j => (cells _ (result_held call i j)).symm),
      memory, writeLimbs, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  apply words_eq
  · simpa [readLimbs, wordAt] using word 0
  · simpa [readLimbs, wordAt] using word 1
  · simpa [readLimbs, wordAt] using word 2
  · simpa [readLimbs, wordAt] using word 3

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem result_from_serial {base : Word} (call : Invocation base)
    {done out : Arm64.State} (effect : effect call.cpu done)
    (preserved : Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved call.cpu done)
    (stack : done.sp = call.cpu.sp) (cpu : CPUProjection done = CPUProjection out)
    (cells : SameCellsOn (scopeAt base call.cpu).protected done.mem out.mem) : Result call out := by
  obtain ⟨words, memory, bytes, returns, status, ok⟩ := effect
  have reg (r : Arm64.Reg) : out.readReg64 r = done.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun t : Arm64.State => t.readReg64 r) cpu).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg encodeLimbs (read_result_words call words memory cells)).trans bytes
  · exact (congrArg Arm64.State.pc cpu).symm.trans returns
  · exact (congrArg Arm64.State.status cpu).symm.trans (status.trans call.live)
  · exact (reg .x0).trans ok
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

private theorem serial_result {base : Word} (call : Invocation base) :
    effect call.cpu (execute call.cpu) := serial call.cpu call.access

private theorem native_path {base : Word} (call : Invocation base) :
    ∃ events, Replay (program base) call.cpu code events (execute call.cpu) := by
  have entry : call.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using call.pc
  obtain ⟨_, _, _, _, status, _⟩ := serial_result call
  exact fragment_replay checkedCode.2 entry call.codeLoaded (status.trans call.live)

set_option maxRecDepth 32768 in
private theorem serial_registers (s : Arm64.State) :
    Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved s (execute s) :=
  decoded_register_frame nativeSaved code s (by decide +kernel)

private theorem serial_stack (s : Arm64.State) : (execute s).sp = s.sp := Crypto.Kzg.FrMul.ARM64.checkStack s code (by decide +kernel)

attribute [local irreducible] execute

noncomputable def clipped {base : Word} (c : Invocation base) :
    Invocation base := by
  let sc := scopeAt base c.cpu
  have eqScope : scopeAt base (view sc c.cpu) = sc := by
    simp [sc, scopeAt, programRegion, resultRegion, leftRegion, rightRegion, modulusRegion]
  refine { cpu := view sc c.cpu
           pc := by simpa using c.pc
           live := by simpa using c.live
           codeValid := c.codeValid
           alignedStack := by simpa [Arm64.State.spAligned] using c.alignedStack
           alignedReturn := by simpa using c.alignedReturn
           resultAligned := by simpa [resultRegion] using c.resultAligned
           leftAligned := by simpa [leftRegion] using c.leftAligned
           rightAligned := by simpa [rightRegion] using c.rightAligned
           modulusAligned := by simpa [modulusRegion] using c.modulusAligned
           resultValid := by simpa [resultRegion] using c.resultValid
           resultLeft := by simpa [resultRegion, leftRegion] using c.resultLeft
           resultRight := by simpa [resultRegion, rightRegion] using c.resultRight
           resultCode := by simpa [resultRegion] using c.resultCode
           resultConstants := by simpa [resultRegion, modulusRegion] using c.resultConstants
           codeLoaded := ?_, left := ?_, right := ?_, constants := ?_,
           writable := ?_, inverseValid := ?_, rightBound := ?_ }
  · rw [view_mem]
    apply code_view c.codeLoaded
    intro i hi
    change ((programRegion base).Contains (base + BitVec.ofNat 64 i) ∨ _) ∨ _
    apply Or.inl; apply Or.inl
    apply caller_region_contains_offset _ c.codeValid
    have length : (program base).code.length = 896 := by change (program 0).code.length = 896; decide +kernel
    simpa [program, Crypto.Poly1305.ARM64.routineImage] using (show i < 896 by omega)
  · refine ⟨by simpa [leftRegion] using c.left.valid, ?_⟩
    intro p hp
    rw [view_mem]
    apply restrict_byte_read _ (c.left.read p hp)
    exact Or.inl (Or.inr (Or.inl hp))
  · refine ⟨by simpa [rightRegion] using c.right.valid, ?_⟩
    intro p hp
    rw [view_mem]
    apply restrict_byte_read _ (c.right.read p hp)
    exact Or.inl (Or.inr (Or.inr (Or.inl hp)))
  · refine ⟨by simpa [modulusRegion] using c.constants.valid, ?_⟩
    intro p hp
    rw [view_mem]
    apply restrict_byte_read _ (c.constants.read p hp)
    exact Or.inl (Or.inr (Or.inr (Or.inr hp)))
  · simpa [view, readLimbs] using c.inverseValid
  · intro p hp
    rw [view_mem]
    exact restrict_byte_write hp (c.writable p hp)
  · simpa [view, readLimbs] using c.rightBound

private theorem clipped_permissions {base : Word} (c : Invocation base) :
    ScopedPermissions (scopeAt base (clipped c).cpu) (clipped c).cpu.mem := by
  simpa [clipped, scopeAt, programRegion, resultRegion, leftRegion, rightRegion, modulusRegion] using
    (view_scoped (scopeAt base c.cpu) c.cpu.mem)

private theorem scheduled {base : Word} (call : Invocation base) (env : call.Environment) :
    ∃ out events, Replay (program base) call.cpu code events (execute call.cpu) ∧
      ScheduledExecution (program base) env 0 call.cpu events out ∧ events.length ≤ 224 ∧
      Result call out ∧ ∀ e ∈ events, CallAccess (scopeAt base call.cpu) (observedAccessEvent e) := by
  obtain ⟨events, path⟩ := native_path call
  have allowed := checkStraightLine_permitted checkedCode.2
  let small := clipped call
  obtain ⟨smallEvents, smallPath⟩ := native_path small
  have same : PublicRegisters publicArgs small.cpu call.cpu := by
    exact ⟨rfl, rfl, fun r hr => view_reg _ _ _⟩
  have trace := publicTrace smallPath path same
  have held := smallPath.borrowed_accesses allowed (clipped_permissions call)
  have owned : ∀ e ∈ events, CallAccess (scopeAt base call.cpu) (observedAccessEvent e) := by
    rw [← trace]
    simpa [small, clipped, scopeAt, programRegion, leftRegion, rightRegion, modulusRegion, resultRegion] using held
  obtain ⟨out, schedule, cpu, cells⟩ := Crypto.Ed25519.FeMul.ARM64.scheduled_owned path allowed env owned 0 call.cpu rfl (fun _ _ => rfl)
  have result := result_from_serial call (serial_result call) (serial_registers call.cpu) (serial_stack call.cpu) cpu cells
  exact ⟨out, events, path, schedule, by rw [path.event_count, checkedCode.1], result,
    owned⟩

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => scopeAt base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound _ := 224
  scheduled := fun {base} call env events out => ScheduledExecution (program base) env 0 call.cpu events out
  costed := fun {base} call env _ events out cost =>
    ScheduledExecution (program base) env 0 call.cpu events out ∧ cost = events.length
  samePublic a b := PublicRegisters publicArgs a.cpu b.cpu

theorem equal_of_extent : Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduled call env
    exact ⟨out, events, native, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := scheduled a envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := scheduled b envB
    rw [← publicTrace runA runB same] at scheduledB
    exact ⟨outA, outB, eventsA, eventsA.length, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

end Crypto.Ed25519.ScalarMul.ARM64.Standard

namespace Crypto.Ed25519.ScalarMul.ARM64.ed25519_scalar_mul

def requirements : Crypto.Baseline.Stateless.Requirements := Standard.specification.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements := Standard.equal_of_extent

end Crypto.Ed25519.ScalarMul.ARM64.ed25519_scalar_mul
