import Proofs.BlsFp6MulV.ARMTrace
import Proofs.BlsFp2MulNr.ARMEqual
import Proofs.BlsFp12Conjugate.Fp6Memory

namespace Crypto.BlsFp6MulV.ARM64

open Crypto.X25519.Add (Word)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp6Neg (Coefficients fullRegion readFp6)
open Crypto.BlsFp12Conjugate (readFp6_common readFp6_agree)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions savedRegister)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.BlsFp2MulNr.ARM64 (saved beforeSub subArgs subEntry subtractCall sub_registers beforeAdd
  afterSub addArgs addEntry additionCall add_registers afterAdd)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def imageRegion (base : Word) (image : Image) : Region :=
  match image with
  | .wrapper => ⟨base, 252⟩
  | .child image => Crypto.BlsFp2MulNr.ARM64.imageRegion (base + BitVec.ofInt 64 arm64CalleeDelta) image

def scopeAt (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (∃ image : Image, (imageRegion base image).Contains p) ∨ (pool s).Contains p ∨
    ((fullRegion (input s)).Contains p ∧ ¬(fullRegion (output s)).Contains p)
  exclusive p := (fullRegion (output s)).Contains p ∨ (stack s).Contains p

structure Invocation (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  loaded : Loaded base cpu
  boundary : Boundary cpu
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  inputAligned : (input cpu).toNat % 8 = 0
  outputAligned : (output cpu).toNat % 8 = 0
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem

def Invocation.Environment {base : Word} (c : Invocation base) :=
  BorrowEnvironment (scopeAt base c.cpu) (fun _ => True)

private def Platform (s t : Arm64.State) : Prop :=
  t.vregs = s.vregs ∧ t.fpsr = s.fpsr ∧ t.tpidrEl0 = s.tpidrEl0 ∧ t.readReg64 .x18 = s.readReg64 .x18

private theorem branch_platform (s : Arm64.State) (delta : Word) :
    RegisterFrame saved s (runDecoded [.bl delta] s) := by
  change RegisterFrame saved s (Crypto.ChaCha20.ARM64.execute (.bl delta) s)
  rw [Crypto.Poly1305.ARM64.call_state]
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r allowed
  have safe : r ≠ 30#5 := by intro e; subst r; contradiction
  simp [Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, safe]

private theorem child_platform (s : Arm64.State) : Platform s (Crypto.BlsFp2MulNr.ARM64.complete s) := by
  let keep := fun n : Nat => n == 18
  have restrict (a b : Arm64.State) (f : RegisterFrame saved a b) : RegisterFrame keep a b := by
    refine ⟨?_, f.vectors, f.fpsr, f.threadPointer⟩
    intro r allowed
    have eq : r.toNat = 18 := beq_iff_eq.mp allowed
    apply f.regs
    simp [saved, eq]
  have head : RegisterFrame keep s (subArgs s) := decoded_register_frame _ beforeSub s (by decide +kernel)
  have subJump : RegisterFrame saved (subArgs s) (subEntry s) := branch_platform _ _
  have sub := sub_registers (subEntry s)
  have args : RegisterFrame saved (afterSub s) (addArgs s) :=
    decoded_register_frame _ beforeAdd (afterSub s) (by decide +kernel)
  have addJump : RegisterFrame saved (addArgs s) (addEntry s) := branch_platform _ _
  have add := add_registers (addEntry s)
  have tail : RegisterFrame keep (afterAdd s) (Crypto.BlsFp2MulNr.ARM64.complete s) := by
    unfold Crypto.BlsFp2MulNr.ARM64.complete Crypto.BlsFp2MulNr.ARM64.afterCopy Crypto.BlsFp2MulNr.ARM64.atCopy
    rw [← Crypto.Poly1305.ARM64.run_append, ← Crypto.Poly1305.ARM64.run_append]
    exact decoded_register_frame _ _ _ (by decide +kernel)
  have preceding := head.trans (restrict _ _ (((subJump.trans sub).trans args).trans (addJump.trans add)))
  exact ⟨tail.vectors.trans preceding.vectors, tail.fpsr.trans preceding.fpsr,
    tail.threadPointer.trans preceding.threadPointer, (tail.regs 18#5 (by decide)).trans
      (preceding.regs 18#5 (by decide))⟩

private theorem serial_platform (s : Arm64.State) : Platform s (complete s) := by
  let keep := fun n : Nat => n == 18
  have front : RegisterFrame keep s (arguments s) := decoded_register_frame _ prepare s (by decide +kernel)
  have jumped := branch_platform (arguments s) (BitVec.ofInt 64 (arm64CalleeDelta - arm64CallOffset))
  have inner := child_platform (childEntry s)
  have tail : RegisterFrame keep (afterChild s) (complete s) := by
    rw [← complete_effect]
    exact decoded_register_frame _ suffix _ (by decide +kernel)
  refine ⟨tail.vectors.trans (inner.1.trans (jumped.vectors.trans front.vectors)),
    tail.fpsr.trans (inner.2.1.trans (jumped.fpsr.trans front.fpsr)),
    tail.threadPointer.trans (inner.2.2.1.trans (jumped.threadPointer.trans front.threadPointer)), ?_⟩
  exact (tail.regs 18#5 (by decide)).trans (inner.2.2.2.trans
    ((jumped.regs 18#5 (by decide)).trans (front.regs 18#5 (by decide))))

structure Result {base : Word} (c : Invocation base) (out : Arm64.State) : Prop where
  value : (readFp6 out.mem (output c.cpu)).values = reference (readFp6 c.cpu.mem (input c.cpu)).bytes
  returns : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  platform : Platform c.cpu out
  outside : ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem end_frame {base : Word} (c : Invocation base) {trace} (route : Route base c.cpu trace) (addr : Word)
    (outside : ¬(scopeAt base c.cpu).exclusive addr) : (complete c.cpu).mem.cells addr = c.cpu.mem.cells addr := by
  have noStack : ¬(stack c.cpu).Contains addr := fun h => outside (.inr h)
  have noOutput : ¬(fullRegion (output c.cpu)).Contains addr := fun h => outside (.inl h)
  rw [route.abi.memory, route.rotation.memory]
  exact (rotation_outside _ _ _ _ addr c.boundary.outputValid noOutput).trans
    ((route.child.preserves _ (fun h => noStack (inner_inside c.cpu c.boundary _ h))
      (fun h => noStack (local_inside c.cpu c.boundary _ (local_region c.cpu ▸ h)))).trans
      (frame_outside c.cpu c.boundary _ (fun h => noStack (frame_inside c.cpu c.boundary _ h))))

private theorem transport {base : Word} (c : Invocation base) {serial out : Arm64.State}
    (cpu : CPUProjection serial = CPUProjection out)
    (cells : SameCellsOn (scopeAt base c.cpu).protected serial.mem out.mem)
    (result : Result c serial) : Result c out := by
  have register (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 r) cpu).symm
  have words : readFp6 serial.mem (output c.cpu) = readFp6 out.mem (output c.cpu) := by
    rw [readFp6_common, readFp6_common]
    exact readFp6_agree _ _ _ c.boundary.outputValid (fun addr hit => cells addr (.inr (.inl hit)))
  refine ⟨(congrArg Coefficients.values words).symm.trans result.value,
    (congrArg Arm64.State.pc cpu).symm.trans result.returns, (congrArg Arm64.State.sp cpu).symm.trans result.stack,
    (congrArg Arm64.State.status cpu).symm.trans result.live, fun i => (register _).trans (result.saved i), ?_, ?_⟩
  · exact ⟨(congrArg Arm64.State.vregs cpu).symm.trans result.platform.1,
      (congrArg Arm64.State.fpsr cpu).symm.trans result.platform.2.1,
      (congrArg Arm64.State.tpidrEl0 cpu).symm.trans result.platform.2.2.1, (register .x18).trans result.platform.2.2.2⟩
  · exact fun addr held excluded => (cells addr held).symm.trans (result.outside addr held excluded)

private theorem trace_count {base : Word} {s : Arm64.State} {trace : Trace} (route : Route base s trace) :
    (trace.events s).length = 164 := by
  have child := route.child.route
  simp only [Trace.events, Crypto.BlsFp2MulNr.ARM64.Trace.events, List.length_append, List.length_singleton,
    route.entry.event_count, route.finish.event_count, child.start.event_count, child.subPath.event_count,
    child.args.event_count, child.addPath.event_count, child.finish.event_count]
  decide +kernel

private theorem checked_call {base : Word} (c : Invocation base) (env : c.Environment) :
    ∃ trace out, Route base c.cpu trace ∧ LinkedSchedule base env 0 c.cpu (trace.events c.cpu) out ∧
      Result c out ∧ ∀ event ∈ trace.events c.cpu, CallAccess (scopeAt base c.cpu) (observedAccessEvent event) := by
  have loaded : Loaded c.cpu.pc c.cpu := by rw [c.pc]; exact c.loaded
  obtain ⟨trace, path⟩ := run c.cpu loaded c.boundary
  have route : Route base c.cpu trace := by simpa only [c.pc] using path
  have value : (readFp6 (complete c.cpu).mem (output c.cpu)).values = reference (readFp6 c.cpu.mem (input c.cpu)).bytes := by
    rw [route.abi.memory, rotated_words c.cpu c.boundary route.child route.rotation]
    exact coefficients_reference _ c.boundary.canonical
  have serial : Result c (complete c.cpu) := ⟨value, route.abi.returns, route.abi.sp, route.abi.running,
    route.abi.saved, serial_platform c.cpu, fun p _ away => end_frame c route p away⟩
  obtain ⟨out, scheduled, cpu, cells⟩ := route.path.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨trace, out, route, scheduled, transport c cpu cells serial, route.path.borrowed_accesses c.permissions⟩

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => 164
  scheduled := fun {base} c env events out => LinkedSchedule base env 0 c.cpu events out
  costed := fun {base} c env _ events out cost => LinkedSchedule base env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_fp6_mul_v

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨trace, out, route, scheduled, result, access⟩ := checked_call c env
    exact ⟨out, trace.events c.cpu, scheduled, (trace_count route).le, result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ access e he⟩
  · intro base s t envS envT same _
    obtain ⟨x, outS, routeS, scheduleS, _, _⟩ := checked_call s envS
    obtain ⟨y, outT, routeT, scheduleT, _, _⟩ := checked_call t envT
    have equalTrace := public_trace s.boundary t.boundary same routeS routeT
    rw [← equalTrace] at scheduleT
    exact ⟨outS, outT, x.events s.cpu, (x.events s.cpu).length, ⟨scheduleS, rfl⟩, ⟨scheduleT, rfl⟩⟩
  · intro base call env profile events out cost h
    exact h.1

#print axioms equal

end bls_fp6_mul_v
end Crypto.BlsFp6MulV.ARM64
