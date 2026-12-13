import Proofs.BlsFp6MulVStandard.RISCVClipped
import Proofs.BlsFp6MulVStandard.RISCVPlatform
import Proofs.BlsFp6MulVStandard.EthLibAdapter
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp6MulVStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine StateAgrees readGpr SystemRegistersAgree)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.BlsFp6Neg (readFp6 fullRegion)
open Crypto.BlsFp6MulV (rotation_outside)
open Crypto.BlsFp12Conjugate (slice_inside readFp6_common readFp6_agree)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.AES128CTR.RISCV64 (Op observations_length)
open Crypto.Poly1305.RISCV64 (callerLeave)
open Crypto.BlsFp12Conjugate.RISCV64 (copyLoop)
open Crypto.BlsFp6MulV.RISCV64 (Phase runCopy)

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
attribute [local irreducible] complete afterCopy afterChild

theorem serial_frame (s : CPU) (b : Boundary s) (i : Inputs s) (r : Run s) (q : Addr)
    (outside : ¬ (scope s).exclusive q) : (complete s).mem.cells q = s.mem.cells q := by
  rw [r.abi.memory, r.rotation.memory]
  have noStack : ¬ (stack s).Contains q := fun h => outside (.inr h)
  have noOutput : ¬ (fullRegion (output s)).Contains q := fun h => outside (.inl h)
  refine (rotation_outside _ _ _ _ q b.resultValid noOutput).trans ((r.child.outside q ?_ ?_).trans ?_)
  · exact fun h => noStack (slice_inside _ 0 32 b.stackValid (by change 0+32 ≤ 240; decide) (by decide) _ h)
  · exact fun h => noStack (slice_inside _ 32 96 b.stackValid (by change 32+96 ≤ 240; decide) (by decide) _ h)
  · exact before_child s i (entered_effect s) q noStack

structure Result {base : Addr} (c : Call base) (out : CPU) : Prop where
  value : (readFp6 out.mem (output c.cpu)).values = ethlibReference (readFp6 c.cpu.mem (input c.cpu)).bytes
  decoded : decodeFp6 (readFp6 out.mem (output c.cpu)).values =
    multiplyByV (readFp6 c.cpu.mem (input c.cpu)).values
  canonical : (readFp6 out.mem (output c.cpu)).canonical
  returnPC : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  status : out.reg 10#5 = 0#64
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  preserved : ∀ g : Reg, g = 3#5 ∨ g = 4#5 → out.reg g = c.cpu.reg g
  frame : ∀ q, (scope c.cpu).protected q → ¬ (scope c.cpu).exclusive q → out.mem.cells q = c.cpu.mem.cells q

private theorem observed_words (m n : Arm64.Memory) (q : Addr) (valid : (fullRegion q).Valid)
    (eq : ∀ p, (fullRegion q).Contains p → m.cells p = n.cells p) : readFp6 m q = readFp6 n q := by
  rw [readFp6_common, readFp6_common]
  exact readFp6_agree _ _ _ valid eq

private theorem words {base : Addr} (c : Call base) (run : Run c.cpu) :
    readFp6 (complete c.cpu).mem (output c.cpu) = Crypto.BlsFp6MulV.rotate (readFp6 c.cpu.mem (input c.cpu)) := by
  rw [run.abi.memory]
  exact rotated_words c.cpu c.boundary run.child c.inputs run.rotation

private theorem verified_result {base : Addr} (c : Call base) (r : Run c.cpu) {out : CPU}
    (related : BorrowAgreement (scope c.cpu).protected (complete c.cpu) out) : Result c out := by
  have data := observed_words out.mem (complete c.cpu).mem (output c.cpu) c.boundary.resultValid
    (fun q h => (related.memory q (.inr (.inl h))).symm)
  have value : (readFp6 out.mem (output c.cpu)).values = ethlibReference (readFp6 c.cpu.mem (input c.cpu)).bytes := by
    rw [data, words c r, ethlib_agreement _ c.inputs.canonical]
    exact Crypto.BlsFp6MulV.coefficients_reference _ c.inputs.canonical
  have reg (g : Reg) : out.reg g = (complete c.cpu).reg g := by simp only [CPU.reg, related.registers]
  refine ⟨value, ?_, output_canonical value, related.pc.symm.trans r.abi.returns,
    (reg _).trans r.abi.stack, (reg _).trans (return_status c.cpu r), fun i => (reg _).trans (r.abi.saved i),
    fun g holds => (reg g).trans (preserved_registers c.cpu r g holds), ?_⟩
  · rw [value]
    exact decoded_ethlib_agreement _ c.inputs.canonical
  · exact fun q own outside => (related.memory q own).symm.trans (serial_frame c.cpu c.boundary c.inputs r q outside)

private theorem placed_inside (s : CPU) (p : Placed s s) (a : Permissions s s) : Placed s (child s) :=
  ((start_path s p a).append (call_path s ((start_path s p a).keeps_placed p))).keeps_placed p

def stepCount : Nat :=
  prepare.length + 1 + Crypto.BlsFp2MulNrStandard.RISCV64.stepCount +
    Phase.high.setup.length + Phase.middle.setup.length + Phase.low.setup.length +
    3 * (12 * copyLoop.length) + ((callerLeave 96).map Op.core).length

private theorem loop_count (s : CPU) (n : Nat) : (loopObservations s n).length = n * copyLoop.length := by
  induction n with
  | zero => simp [loopObservations]
  | succ n ih => simp [loopObservations, observations_length, ih, Nat.succ_mul]

theorem trace_cost (s : CPU) : (observation s).length = stepCount := by
  simp only [observation, phaseEvents, List.length_append, observations_length, List.length_cons, List.length_nil,
    Crypto.BlsFp2MulNrStandard.RISCV64.trace_size, loop_count, stepCount]
  omega

structure VerifiedRun {base : Addr} (c : Call base) (env : Environment c)
    (serial out : CPU) (machine : Machine) (obs : List (List Access)) : Prop where
  count : obs.length = stepCount
  path : Path c.cpu c.cpu obs serial
  scheduled : ScheduledPath c.cpu env.schedule 0 c.cpu obs out
  sail : SailRun env.schedule 0 c.machine c.cpu obs machine out
  agreement : StateAgrees machine out
  system : SystemRegistersAgree c.machine machine
  data : Result c out
  serialFrame : ∀ q, ¬ (scope c.cpu).exclusive q → serial.mem.cells q = c.cpu.mem.cells q
  preservedSail : ∀ g : Reg, g = 3#5 ∨ g = 4#5 → readGpr machine g = readGpr c.machine g
  access : ∀ e ∈ obs, ∀ a ∈ e, CallAccess (scope c.cpu) (memoryEvent a)

private theorem actual_execution {base : Addr} (c : Call base) (env : Environment c) :
    ∃ out machine, VerifiedRun c env (complete c.cpu) out machine (observation c.cpu) := by
  have grant := permissions c.cpu c.boundary c.inputs c.outAligned c.outWrite
  have original := run c.cpu c.boundary c.inputs c.placed grant
  let s := limited c.cpu
  have b := limited_boundary c.cpu c.boundary
  have i := limited_inputs c.cpu c.inputs
  have p := limited_placed c
  have a := permissions s b i c.outAligned (limited_writable c)
  have clipped := run s b i p a
  have paired := public_trace i c.inputs (placed_inside s p a) (placed_inside c.cpu c.placed grant)
    (limited_public c.cpu) clipped original
  have allowed := clipped.path.borrowed_accesses (limited_permissions c.cpu)
  rw [paired] at allowed
  obtain ⟨out, scheduled, related⟩ := original.path.scheduled env.schedule 0 c.placed
    (held c) (BorrowAgreement.refl _ _) allowed
  obtain ⟨machine, sail, agrees, system⟩ := scheduled.to_sail (sail_placement c) allowed c.board c.agreement
  have result := verified_result c original related
  refine ⟨out, machine, trace_cost c.cpu, original.path, scheduled, sail, agrees, system, result,
    serial_frame c.cpu c.boundary c.inputs original, ?_, allowed⟩
  intro g keep
  exact (agrees.regs.gprs g).trans ((congrArg some (result.preserved g keep)).trans (c.agreement.regs.gprs g).symm)

theorem paired_equal {base : Addr} (a b : Call base) (ea : Environment a) (eb : Environment b)
    (same : SamePublic a.cpu b.cpu) :
    ∃ ta tb ma mb obs,
      VerifiedRun a ea (complete a.cpu) ta ma obs ∧ VerifiedRun b eb (complete b.cpu) tb mb obs := by
  obtain ⟨ta, ma, r⟩ := actual_execution a ea
  obtain ⟨tb, mb, t⟩ := actual_execution b eb
  have ga := permissions a.cpu a.boundary a.inputs a.outAligned a.outWrite
  have gb := permissions b.cpu b.boundary b.inputs b.outAligned b.outWrite
  have traces := public_trace a.inputs b.inputs (placed_inside a.cpu a.placed ga) (placed_inside b.cpu b.placed gb)
    same (run a.cpu a.boundary a.inputs a.placed ga) (run b.cpu b.boundary b.inputs b.placed gb)
  exact ⟨ta, tb, ma, mb, _, r, traces.symm ▸ t⟩

structure Output where
  native : CPU
  sail : Machine

def Executed {base : Addr} (c : Call base) (env : Environment c)
    (events : List (List Access)) (out : Output) : Prop :=
  SailRun env.schedule 0 c.machine c.cpu events out.sail out.native ∧
  ScheduledPath c.cpu env.schedule 0 c.cpu events out.native ∧
  StateAgrees out.sail out.native ∧ SystemRegistersAgree c.machine out.sail ∧
  ∃ serial, Path c.cpu c.cpu events serial ∧
    ∀ q, ¬ (scope c.cpu).exclusive q → serial.mem.cells q = c.cpu.mem.cells q

structure VerifiedResult {base : Addr} (c : Call base) (out : Output) : Prop where
  native : Result c out.native
  preservedSail : ∀ g : Reg, g = 3#5 ∨ g = 4#5 → readGpr out.sail g = readGpr c.machine g

def VerifiedRun.executed {base : Addr} {c : Call base} {env : Environment c} {serial out machine events}
    (r : VerifiedRun c env serial out machine events) : Executed c env events ⟨out, machine⟩ :=
  ⟨r.sail, r.scheduled, r.agreement, r.system, serial, r.path, r.serialFrame⟩

def specification : Crypto.HMACSHA256.BorrowedNative where
  State := Output
  Event := List Access
  Call := Call
  Environment := Environment
  Profile := fun _ => List Access → Nat
  scope c := scope c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env tick s := env.event tick s.native
  permittedEnvironment env tick s := env.permitted tick s.native
  result := VerifiedResult
  stepBound := fun _ => stepCount
  scheduled := Executed
  costed := fun c env profile events out cost => Executed c env events out ∧ cost = (events.map profile).sum
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_fp6_mul_v

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨out, machine, r⟩ := actual_execution c env
    exact ⟨⟨out, machine⟩, observation c.cpu, r.executed, Nat.le_of_eq r.count, ⟨r.data, r.preservedSail⟩,
      fun e he a ha => by
        obtain ⟨op, member, rfl⟩ := List.mem_map.mp ha
        exact r.access e he op member⟩
  · intro base a b ea eb same profile
    obtain ⟨ta, tb, ma, mb, events, ra, rb⟩ := paired_equal a b ea eb same
    exact ⟨⟨ta, ma⟩, ⟨tb, mb⟩, events, _, ⟨ra.executed, rfl⟩, ⟨rb.executed, rfl⟩⟩

end bls_fp6_mul_v

#print axioms bls_fp6_mul_v.equal

end Crypto.BlsFp6MulVStandard.RISCV64
