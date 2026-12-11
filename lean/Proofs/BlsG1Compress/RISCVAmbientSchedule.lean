import Proofs.BlsG1Compress.RISCVAmbientFields
import Proofs.BlsG1Compress.RISCVSchedule

namespace Crypto.BlsG1Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

local notation "AffineSail" => Crypto.BlsG1Affine.RISCV64.SailPath

private theorem affine_actual {base : Addr} {c : Caller base} {serial actual t : CPU} {events : List (List Access)}
    (path : Crypto.BlsG1Affine.RISCV64.Native (affineInvocation (clip c)) (affineEntry (clip c).cpu) events t)
    (env : c.Environment) (tick : Nat) (seen : affineEntry (clip c).cpu = view (scope base c.cpu) serial)
    (same : BorrowAgreement (scope base c.cpu).protected serial actual)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine actual) :
    ∃ final out physical, AffineSail env.schedule (Callee.affine.base base) tick machine actual events final out ∧
      Retirement c serial t events machine physical out final := by
  let child := affineInvocation (clip c)
  have ambient : child.ambient = scope base c.cpu := affineInvocation_scope (clip c)
  let schedule : Crypto.RISCV64.MemorySchedule child.ambient.protected := ambient.symm ▸ env.schedule
  have readOnly (p : Addr)
      (h : (Crypto.BlsFpInverse.RISCV64.Standard.inverseArea (Crypto.BlsG1Affine.RISCV64.inverseBase child.cpu)).Contains p) :
      ¬child.ambient.exclusive p := by
    rw [ambient]
    intro writes
    apply c.noCodeWrite p writes
    refine ⟨.affine .inverse, ?_⟩
    change (Crypto.BlsFpInverse.RISCV64.Standard.inverseArea (inverseAddress base)).Contains p
    have pc : child.cpu.pc = Callee.affine.base base := child.pc
    simpa only [Crypto.BlsG1Affine.RISCV64.inverseBase, inverseAddress, pc] using h
  have keep : ∀ p, child.ambient.protected p → RAMWindow p 1 := by rw [ambient]; exact env.ram
  have eq : child.cpu = view child.ambient serial := by
    rw [affineInvocation_cpu, ambient]
    exact seen
  have agree : BorrowAgreement child.ambient.protected serial actual := by rw [ambient]; exact same
  obtain ⟨physical, out, final, raw, sail, clipped, frame, agrees, stable, related⟩ :=
    Crypto.BlsG1Affine.RISCV64.Ambient.full_execution (env := schedule) path readOnly keep tick eq agree board state
  have pc : child.cpu.pc = Callee.affine.base base := child.pc
  rw [pc] at sail
  refine ⟨final, out, physical, ?_, ⟨.affine pc raw, ?_, ?_, agrees, stable, ?_⟩⟩
  · exact affine_schedule_transport ambient env.schedule _ _ sail
  · simpa only [ambient] using clipped
  · simpa only [ambient] using frame
  · simpa only [ambient] using related

def AmbientSailExecution {base : Addr} {c : Caller base} (env : c.Environment) (events : List (List Access)) (out : CPU) : Prop :=
  ∃ (e : Events) (m₁ m₂ m₃ m₄ m₅ m₆ final : Machine) (s₁ s₂ s₃ s₄ s₅ s₆ : CPU),
    SailRun env.schedule 0 env.machine c.cpu e.head m₁ s₁ ∧
    AffineSail env.schedule (Callee.affine.base base) e.head.length m₁ s₁ e.affine m₂ s₂ ∧
    SailRun env.schedule (e.head.length + e.affine.length) m₂ s₂ e.callBytes m₃ s₃ ∧
    PolySailRun env.schedule (e.head.length + e.affine.length + e.callBytes.length) m₃ s₃ e.bytes m₄ s₄ ∧
    SailRun env.schedule (e.head.length + e.affine.length + e.callBytes.length + e.bytes.length) m₄ s₄ e.callSign m₅ s₅ ∧
    PolySailRun env.schedule (e.head.length + e.affine.length + e.callBytes.length + e.bytes.length + e.callSign.length)
      m₅ s₅ e.sign m₆ s₆ ∧
    SailRun env.schedule (e.head.length + e.affine.length + e.callBytes.length + e.bytes.length + e.callSign.length + e.sign.length)
      m₆ s₆ e.tail final out ∧ StateAgrees final out ∧ SystemRegistersAgree env.machine final ∧ events = e.all

def Scheduled {base : Addr} {c : Caller base} (env : c.Environment) (events : List (List Access)) (out : CPU) : Prop :=
  AmbientSailExecution env events out ∧
  ∃ serial, FullPath base c.cpu c.cpu events serial ∧
    ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

structure AmbientResult {base : Addr} (c : Caller base) (out : CPU) : Prop where
  bytes : (readLimbs out.mem (output c.cpu).base).bytes = reference (point c.cpu)
  status : out.reg 10#5 = 0#64
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = c.cpu.reg r
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5500000 in
theorem realize_ambient {base : Addr} (c : Caller base) (env : c.Environment) {e : Events} {aff bytes sign : CPU}
    (run : SerialPath (clip c) e aff bytes sign) : ∃ out, Scheduled env e.all out ∧ AmbientResult c out := by
  obtain ⟨m₁, s₁, serial₁, front, ret₁⟩ := wrapper_actual run.head (context_initial (clip c)) env 0
    rfl (BorrowAgreement.refl _ _) env.board env.initial
  obtain ⟨m₂, s₂, serial₂, core, ret₂⟩ := affine_actual run.affine env e.head.length
    ret₁.clipped ret₁.related (env.board.of_system ret₁.stable) ret₁.agrees
  have stable₂ := ret₁.stable.trans ret₂.stable
  obtain ⟨m₃, s₃, serial₃, forward, ret₃⟩ := wrapper_actual run.bytesCall run.affineContext env
    (e.head.length + e.affine.length) ret₂.clipped ret₂.related (env.board.of_system stable₂) ret₂.agrees
  have stable₃ := stable₂.trans ret₃.stable
  obtain ⟨a, b, d, f, g, p, q, r, s, equalBytes, pathBytes⟩ := run.bytesPath
  obtain ⟨m₄, s₄, serial₄, encode, ret₄⟩ := pathBytes.retire_ambient
    (bytes_call_context run.affineFacts run.affineContext) env (e.head.length + e.affine.length + e.callBytes.length)
    ret₃.clipped ret₃.related (env.board.of_system stable₃) ret₃.agrees
  have stable₄ := stable₃.trans ret₄.stable
  obtain ⟨m₅, s₅, serial₅, next, ret₅⟩ := wrapper_actual run.signCall run.bytesContext env
    (e.head.length + e.affine.length + e.callBytes.length + e.bytes.length) ret₄.clipped ret₄.related (env.board.of_system stable₄) ret₄.agrees
  have stable₅ := stable₄.trans ret₅.stable
  obtain ⟨a, b, d, f, g, p, q, r, s, equalSign, pathSign⟩ := run.signPath
  obtain ⟨m₆, s₆, serial₆, select, ret₆⟩ := pathSign.retire_ambient
    (sign_call_context run.bytesFacts run.bytesContext) env
    (e.head.length + e.affine.length + e.callBytes.length + e.bytes.length + e.callSign.length)
    ret₅.clipped ret₅.related (env.board.of_system stable₅) ret₅.agrees
  have stable₆ := stable₅.trans ret₆.stable
  obtain ⟨final, out, physical, leave, last⟩ := wrapper_actual run.tail run.signContext env
    (e.head.length + e.affine.length + e.callBytes.length + e.bytes.length + e.callSign.length + e.sign.length)
    ret₆.clipped ret₆.related (env.board.of_system stable₆) ret₆.agrees
  have total := (((((ret₁.append ret₂).append ret₃).append ret₄).append ret₅).append ret₆).append last
  rw [← equalBytes] at encode
  rw [← equalSign] at select
  have raw : FullPath base c.cpu c.cpu e.all physical := by
    simpa only [Events.all, equalBytes, equalSign, List.append_assoc] using total.raw
  have reg (r : Reg) : out.reg r = physical.reg r := by unfold CPU.reg; rw [total.related.registers]
  have bytes : readLimbs out.mem (output c.cpu).base = readLimbs physical.mem (output c.cpu).base :=
    Crypto.BlsFp2Mul.read_field_agree _ c.outputWindow.extent
      (fun p hit => (total.related.memory p (.inr (.inl hit))).symm)
  have src : point (clip c).cpu = point c.cpu := by
    change point (view (scope base c.cpu) c.cpu) = point c.cpu
    simp only [point, view_mem, limbs_view]
    rfl
  have value := run.result
  rw [total.clipped] at value
  refine ⟨out, ⟨⟨e, m₁, m₂, m₃, m₄, m₅, m₆, final, s₁, s₂, s₃, s₄, s₅, s₆,
    front, core, forward, encode, next, select, leave, last.agrees, total.stable, rfl⟩,
    physical, raw, total.frame⟩, ⟨?_, (reg _).trans value.status, total.related.pc.symm.trans value.pc,
      (reg _).trans value.stack, fun i => (reg _).trans (value.saved i), fun r h => (reg _).trans (value.fixed r h), ?_⟩⟩
  · have eq := value.bytes
    rw [src, view_mem, limbs_view] at eq
    exact (congrArg Crypto.BlsFpNeg.Words.bytes bytes).trans eq
  · intro p held away
    exact (total.related.memory p held).symm.trans (total.frame p away)

end Crypto.BlsG1Compress.RISCV64
