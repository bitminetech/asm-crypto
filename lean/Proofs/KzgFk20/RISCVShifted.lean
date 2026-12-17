import Proofs.BlsSkToPk.RISCVNativeFrame
import Proofs.BlsG1Compress.RISCVEqual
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

private theorem fk_affine_actual {base : Addr} {c : Caller base} {serial actual t : CPU} {events : List (List Access)}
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

def ShiftedExecution {base : Addr} {c : Caller base} (env : c.Environment) (m : Machine) (actual : CPU) (events : List (List Access)) (out : CPU) (final : Machine) : Prop :=
  ∃ (e : Events) (m₁ m₂ m₃ m₄ m₅ m₆ : Machine) (s₁ s₂ s₃ s₄ s₅ s₆ : CPU),
    SailRun env.schedule 0 m actual e.head m₁ s₁ ∧
    AffineSail env.schedule (Callee.affine.base base) e.head.length m₁ s₁ e.affine m₂ s₂ ∧
    SailRun env.schedule (e.head.length + e.affine.length) m₂ s₂ e.callBytes m₃ s₃ ∧
    PolySailRun env.schedule (e.head.length + e.affine.length + e.callBytes.length) m₃ s₃ e.bytes m₄ s₄ ∧
    SailRun env.schedule (e.head.length + e.affine.length + e.callBytes.length + e.bytes.length) m₄ s₄ e.callSign m₅ s₅ ∧
    PolySailRun env.schedule (e.head.length + e.affine.length + e.callBytes.length + e.bytes.length + e.callSign.length)
      m₅ s₅ e.sign m₆ s₆ ∧
    SailRun env.schedule (e.head.length + e.affine.length + e.callBytes.length + e.bytes.length + e.callSign.length + e.sign.length)
      m₆ s₆ e.tail final out ∧ StateAgrees final out ∧ SystemRegistersAgree m final ∧ events = e.all



theorem retire_fk {base : Addr} (c : Caller base) (env : c.Environment) {e : Events} {aff bytes sign : CPU}
    (run : SerialPath (clip c) e aff bytes sign) {serial actual : CPU} {m : Machine}
    (seen : (clip c).cpu = view (scope base c.cpu) serial)
    (same : BorrowAgreement (scope base c.cpu).protected serial actual)
    (board : ScalarBoard m) (initial : StateAgrees m actual) :
    ∃ final out physical, ShiftedExecution env m actual e.all out final ∧
      Retirement c serial (returned (emitted sign)) e.all m physical out final := by
  obtain ⟨m₁, s₁, serial₁, front, ret₁⟩ := wrapper_actual run.head (context_initial (clip c)) env 0
    seen same board initial
  obtain ⟨m₂, s₂, serial₂, core, ret₂⟩ := fk_affine_actual run.affine env e.head.length
    ret₁.clipped ret₁.related (board.of_system ret₁.stable) ret₁.agrees
  have stable₂ := ret₁.stable.trans ret₂.stable
  obtain ⟨m₃, s₃, serial₃, forward, ret₃⟩ := wrapper_actual run.bytesCall run.affineContext env
    (e.head.length + e.affine.length) ret₂.clipped ret₂.related (board.of_system stable₂) ret₂.agrees
  have stable₃ := stable₂.trans ret₃.stable
  obtain ⟨a, b, d, f, g, p, q, r, s, equalBytes, pathBytes⟩ := run.bytesPath
  obtain ⟨m₄, s₄, serial₄, encode, ret₄⟩ := pathBytes.retire_ambient
    (bytes_call_context run.affineFacts run.affineContext) env (e.head.length + e.affine.length + e.callBytes.length)
    ret₃.clipped ret₃.related (board.of_system stable₃) ret₃.agrees
  have stable₄ := stable₃.trans ret₄.stable
  obtain ⟨m₅, s₅, serial₅, next, ret₅⟩ := wrapper_actual run.signCall run.bytesContext env
    (e.head.length + e.affine.length + e.callBytes.length + e.bytes.length) ret₄.clipped ret₄.related (board.of_system stable₄) ret₄.agrees
  have stable₅ := stable₄.trans ret₅.stable
  obtain ⟨a, b, d, f, g, p, q, r, s, equalSign, pathSign⟩ := run.signPath
  obtain ⟨m₆, s₆, serial₆, select, ret₆⟩ := pathSign.retire_ambient
    (sign_call_context run.bytesFacts run.bytesContext) env
    (e.head.length + e.affine.length + e.callBytes.length + e.bytes.length + e.callSign.length)
    ret₅.clipped ret₅.related (board.of_system stable₅) ret₅.agrees
  have stable₆ := stable₅.trans ret₆.stable
  obtain ⟨final, out, physical, leave, last⟩ := wrapper_actual run.tail run.signContext env
    (e.head.length + e.affine.length + e.callBytes.length + e.bytes.length + e.callSign.length + e.sign.length)
    ret₆.clipped ret₆.related (board.of_system stable₆) ret₆.agrees
  have total := (((((ret₁.append ret₂).append ret₃).append ret₄).append ret₅).append ret₆).append last
  rw [← equalBytes] at encode
  rw [← equalSign] at select

  refine ⟨final,out,physical,⟨e,m₁,m₂,m₃,m₄,m₅,m₆,s₁,s₂,s₃,s₄,s₅,s₆,
    front,core,forward,encode,next,select,leave,last.agrees,total.stable,rfl⟩,?_⟩
  simpa only [Events.all,equalBytes,equalSign,List.append_assoc] using total

open Crypto.BlsSkToPk.RISCV64 (restrictSchedule Held held_op held_affine)

theorem ShiftedExecution.holds {base : Addr} {c : Caller base} {ctx : c.Environment}
    {m n : Machine} {s t : CPU} {e : List (List Access)}
    {P : Addr → Prop} {env : Crypto.RISCV64.MemorySchedule P}
    (inclusion : ∀ p, (scope base c.cpu).protected p → P p)
    (eq : ctx.schedule = restrictSchedule env inclusion)
    (path : ShiftedExecution ctx m s e t n) : Held P s e t := by
  obtain ⟨parts,_,_,_,_,_,_,_,_,_,_,_,_,a,b,c₁,d,f,g,h,_,_,rfl⟩ := path
  rw [eq] at a b c₁ d f g h
  have left := (held_op .aes a).append (held_affine b)
  have mid := (left.append (held_op .aes c₁)).append (held_op .poly d)
  exact ((mid.append (held_op .aes f)).append (held_op .poly g)).append (held_op .aes h)


#print axioms retire_fk
end Crypto.BlsG1Compress.RISCV64
