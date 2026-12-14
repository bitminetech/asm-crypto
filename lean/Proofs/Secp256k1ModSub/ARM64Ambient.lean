import Proofs.Secp256k1ModSub.ARMEqual
import Proofs.Ed25519FeMul.ARM64AmbientSchedule
import Reference.ModularSub
import Reference.ModularAdd
import Proofs.ARM64.ImportedABI
import Proofs.Poly1305.ARM64Scheduling
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Secp256k1.ModSub.ARM64.Standard

open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_scoped code_view restrict_byte_read restrict_byte_write)

open Crypto.P256.ModAdd
open Crypto.Ed25519.ScalarAdd.ARM64 (Access ReadBlock writeLimbs readLimbs wordAt publicRegisters)
open Crypto.P256.ModSub (referenceDifference)

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters decoded_register_frame nativeSaved)
open EthLib.Base.ByteOrder (ofLE toLE)

def resultRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x3, 32⟩
def leftRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 32⟩
def rightRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 32⟩
def modulusRegion (modulusBytes : Nat) (s : Arm64.State) : Region := ⟨s.readReg64 .x2, modulusBytes⟩
def programRegion (base : Word) : Region := ⟨base, 92⟩

def scopeAt (modulusBytes : Nat) (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (programRegion base).Contains p ∨
    (leftRegion s).Contains p ∨ (rightRegion s).Contains p ∨ (modulusRegion modulusBytes s).Contains p
  exclusive p := (resultRegion s).Contains p

abbrev encodeLimbs (words : Words) : NumberBytes := toLE 32 words.value

private theorem encoded_value (words : Words) : ofLE (encodeLimbs words) = words.value := by
  rw [EthLib.Base.ByteOrder.ofLE_toLE]
  exact Nat.mod_eq_of_lt words.value_lt

structure Readable (r : Region) (m : Arm64.Memory) : Prop where
  valid : r.Valid
  read : ∀ p, r.Contains p → m.canRead p 1 = true

structure Invocation (modulusBytes : Nat) (base : Word) where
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
  modulusAligned : (cpu.readReg64 .x2).toNat % 8 = 0
  modulusEnough : 32 ≤ modulusBytes
  left : Readable (leftRegion cpu) cpu.mem
  right : Readable (rightRegion cpu) cpu.mem
  modulus : Readable (modulusRegion modulusBytes cpu) cpu.mem
  resultValid : (resultRegion cpu).Valid
  resultLeft : (resultRegion cpu).Disjoint (leftRegion cpu)
  resultRight : (resultRegion cpu).Disjoint (rightRegion cpu)
  resultCode : (resultRegion cpu).Disjoint (programRegion base)
  resultModulus : (resultRegion cpu).Disjoint (modulusRegion modulusBytes cpu)
  writable : ∀ p, (resultRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  leftBound : (readLimbs cpu.mem (cpu.readReg64 .x0)).value < (readLimbs cpu.mem (cpu.readReg64 .x2)).value
  rightBound : (readLimbs cpu.mem (cpu.readReg64 .x1)).value < (readLimbs cpu.mem (cpu.readReg64 .x2)).value

def Invocation.Environment {modulusBytes : Nat} {base : Word} (call : Invocation modulusBytes base) :=
  BorrowEnvironment (scopeAt modulusBytes base call.cpu) (fun _ => True)

private theorem readable_block {r : Region} {m : Arm64.Memory} (size : 32 ≤ r.bytes)
    (h : Readable r m) : ReadBlock m r.base := by
  have each (off : Nat) (fit : off + 8 ≤ 32) : m.canRead (r.base + BitVec.ofNat 64 off) 8 = true :=
    caller_region_read _ _ h.valid h.read off 8 (Nat.le_trans fit size)
  exact ⟨by simpa using each 0 (by decide), each 8 (by decide), each 16 (by decide), each 24 (by decide)⟩

private theorem Invocation.access {modulusBytes : Nat} {base : Word} (call : Invocation modulusBytes base) : Access call.cpu := by
  have write (off : Nat) (fit : off + 8 ≤ 32) :
      call.cpu.mem.canWrite (call.cpu.readReg64 .x3 + BitVec.ofNat 64 off) 8 = true :=
    caller_region_write _ _ call.resultValid call.writable off 8 fit
  exact ⟨readable_block (by change 32 ≤ 32; exact Nat.le_refl _) call.left,
    readable_block (by change 32 ≤ 32; exact Nat.le_refl _) call.right,
    readable_block call.modulusEnough call.modulus,
    ⟨by simpa using write 0 (by decide), write 8 (by decide), write 16 (by decide), write 24 (by decide)⟩⟩

def resultOf {modulusBytes : Nat} {base : Word} (call : Invocation modulusBytes base) : NumberBytes :=
  let s := call.cpu
  referenceDifference (encodeLimbs (readLimbs s.mem (s.readReg64 .x0)))
    (encodeLimbs (readLimbs s.mem (s.readReg64 .x1))) (encodeLimbs (readLimbs s.mem (s.readReg64 .x2)))

structure Result {modulusBytes : Nat} {base : Word} (call : Invocation modulusBytes base) (out : Arm64.State) : Prop where
  bytes : encodeLimbs (readLimbs out.mem (call.cpu.readReg64 .x3)) = resultOf call
  returns : out.pc = call.cpu.readReg64 .lr
  status : out.status = .Running
  returnCode : out.readReg64 .x0 = 0
  abi : ModeledCPUABI call.cpu out
  frame : ∀ p, (scopeAt modulusBytes base call.cpu).protected p → ¬(resultRegion call.cpu).Contains p →
    out.mem.cells p = call.cpu.mem.cells p

private theorem result_held {modulusBytes : Nat} {base : Word} (call : Invocation modulusBytes base) (limb : Fin 4) (j : Fin 8) :
    (scopeAt modulusBytes base call.cpu).protected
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

noncomputable def clipped {n : Nat} {base : Word} (c : Invocation n base) :
    Crypto.Secp256k1.ModSub.ARM64.Invocation n base := by
  let sc := scopeAt n base c.cpu
  have eqScope : scopeAt n base (view sc c.cpu) = sc := by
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
           modulusEnough := c.modulusEnough
           resultValid := by simpa [resultRegion] using c.resultValid
           resultLeft := by simpa [resultRegion, leftRegion] using c.resultLeft
           resultRight := by simpa [resultRegion, rightRegion] using c.resultRight
           resultCode := by simpa [resultRegion] using c.resultCode
           resultModulus := by simpa [resultRegion, modulusRegion] using c.resultModulus
           codeLoaded := ?_, left := ?_, right := ?_, modulus := ?_,
           writable := ?_, permissions := ?_, leftBound := ?_, rightBound := ?_ }
  · rw [view_mem]
    apply code_view c.codeLoaded
    intro i hi
    change ((programRegion base).Contains (base + BitVec.ofNat 64 i) ∨ _) ∨ _
    apply Or.inl; apply Or.inl
    apply caller_region_contains_offset _ c.codeValid
    have length : (program base).code.length = 92 := by change (program 0).code.length = 92; decide +kernel
    simpa [program, Crypto.Poly1305.ARM64.routineImage] using (show i < 92 by omega)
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
  · refine ⟨by simpa [modulusRegion] using c.modulus.valid, ?_⟩
    intro p hp
    rw [view_mem]
    apply restrict_byte_read _ (c.modulus.read p hp)
    exact Or.inl (Or.inr (Or.inr (Or.inr hp)))
  · intro p hp
    rw [view_mem]
    exact restrict_byte_write hp (c.writable p hp)
  · change ScopedPermissions (scopeAt n base (view sc c.cpu)) (view sc c.cpu).mem
    rw [eqScope, view_mem]
    exact view_scoped sc c.cpu.mem
  · simpa [view, readLimbs] using c.leftBound
  · simpa [view, readLimbs] using c.rightBound

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem finish {modulusBytes : Nat} {base : Word} (call : Invocation modulusBytes base)
    {done out : Arm64.State}
    (memory : done.mem = writeLimbs call.cpu.mem (call.cpu.readReg64 .x3)
      (subtractResidues (readLimbs call.cpu.mem (call.cpu.readReg64 .x0))
        (readLimbs call.cpu.mem (call.cpu.readReg64 .x1)) (readLimbs call.cpu.mem (call.cpu.readReg64 .x2))))
    (live : done.status = call.cpu.status) (pc : done.pc = call.cpu.readReg64 .lr)
    (stack : done.sp = call.cpu.sp) (status : done.readReg64 .x0 = 0)
    (preserved : Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved call.cpu done)
    (cpu : CPUProjection done = CPUProjection out)
    (cells : SameCellsOn (scopeAt modulusBytes base call.cpu).protected done.mem out.mem) :
    Result call out := by
  let s := call.cpu
  have reg (r : Arm64.Reg) : out.readReg64 r = done.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun t : Arm64.State => t.readReg64 r) cpu).symm
  have word (i : Fin 4) :
      out.mem.read64 (s.readReg64 .x3 + BitVec.ofNat 64 (8 * i.val)) =
        wordAt (subtractResidues (readLimbs s.mem (s.readReg64 .x0)) (readLimbs s.mem (s.readReg64 .x1))
          (readLimbs s.mem (s.readReg64 .x2))) i.val := by
    rw [read64_eq_of_cells _ (fun j => (cells _ (result_held call i j)).symm),
      memory, writeLimbs, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have limbs : readLimbs out.mem (s.readReg64 .x3) =
        subtractResidues (readLimbs s.mem (s.readReg64 .x0)) (readLimbs s.mem (s.readReg64 .x1))
          (readLimbs s.mem (s.readReg64 .x2)) := by
      apply words_eq
      · simpa [readLimbs, wordAt] using word 0
      · simpa [readLimbs, wordAt] using word 1
      · simpa [readLimbs, wordAt] using word 2
      · simpa [readLimbs, wordAt] using word 3
    rw [limbs, resultOf]
    exact subtractResidues_bytes _ _ _ call.leftBound call.rightBound
  · exact (congrArg Arm64.State.pc cpu).symm.trans pc
  · exact (congrArg Arm64.State.status cpu).symm.trans (live.trans call.live)
  · exact (reg .x0).trans status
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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem scheduled {modulusBytes : Nat} {base : Word} (call : Invocation modulusBytes base) (env : call.Environment) :
    ∃ out events, Replay (program base) call.cpu code events (execute call.cpu) ∧
      ScheduledExecution (program base) env 0 call.cpu events out ∧ events.length ≤ 23 ∧
      Result call out ∧ ∀ e ∈ events, CallAccess (scopeAt modulusBytes base call.cpu) (observedAccessEvent e) := by
  let s := call.cpu
  have serial := serial_effect s call.access
  have replay := actual_run base s call.pc call.codeLoaded (serial.2.1.trans call.live)
  have preserved := decoded_register_frame nativeSaved code s (by decide +kernel)
  change (∃ events, Replay (program base) s code events (execute s)) at replay
  change Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved s (execute s) at preserved
  generalize hdone : execute s = done at serial replay preserved ⊢
  obtain ⟨events, path⟩ := replay
  obtain ⟨memory, live, pc, stack, status⟩ := serial
  have allowed := checkStraightLine_permitted verified_code.2.1
  let small := clipped call
  have smallSerial := serial_effect small.cpu small.access
  obtain ⟨smallEvents, smallPath⟩ := actual_run base small.cpu small.pc small.codeLoaded (smallSerial.2.1.trans small.live)
  have same : PublicRegisters publicRegisters small.cpu s := by
    exact ⟨rfl, rfl, fun r hr => view_reg _ _ _⟩
  have trace := Crypto.Ed25519.ScalarAdd.ARM64.paired_events smallPath path same verified_code.2.2
  have held := smallPath.borrowed_accesses allowed small.permissions
  have owned : ∀ e ∈ events, CallAccess (scopeAt modulusBytes base call.cpu) (observedAccessEvent e) := by
    rw [← trace]
    simpa [small, clipped, scopeAt, programRegion, leftRegion, rightRegion, modulusRegion, resultRegion] using held
  obtain ⟨out, schedule, cpu, cells⟩ := Crypto.Ed25519.FeMul.ARM64.scheduled_owned path allowed env owned 0 s rfl (fun _ _ => rfl)
  exact ⟨out, events, path, schedule, by rw [path.event_count, verified_code.1],
    finish call memory live pc stack status preserved cpu cells, owned⟩

def specification (modulusBytes : Nat) : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation modulusBytes
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => scopeAt modulusBytes base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound _ := 23
  scheduled := fun {base} call env events out => ScheduledExecution (program base) env 0 call.cpu events out
  costed := fun {base} call env _ events out cost =>
    ScheduledExecution (program base) env 0 call.cpu events out ∧ cost = events.length
  samePublic a b := PublicRegisters publicRegisters a.cpu b.cpu

theorem equal_of_extent (modulusBytes : Nat) : Stateless.Equal (specification modulusBytes).requirements := by
  refine (specification modulusBytes).equal ?_ ?_ (fun _ => ()) ?_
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


end Crypto.Secp256k1.ModSub.ARM64.Standard
