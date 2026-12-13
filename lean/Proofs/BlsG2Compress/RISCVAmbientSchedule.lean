import Proofs.BlsG2Compress.RISCVAmbientFields
import Proofs.BlsG2Compress.RISCVSchedule

namespace Crypto.BlsG2Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_register restricted_read8)
open Crypto.BlsG2Compress (outputBytes)
open Crypto.BlsG2Affine.RISCV64.Ambient (scheduled_full)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

inductive PhysicalPath {base : Addr} {c : Caller base} (env : c.Environment) :
    Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | wrapper {tick m s events final t} (walk : SailRun env.schedule tick m s events final t) :
      PhysicalPath env tick m s events final t
  | affine {tick m s events final t}
      (walk : Crypto.BlsG2Affine.RISCV64.SailPath env.schedule (inverseAddress base) tick m s events final t) :
      PhysicalPath env tick m s events final t
  | polynomial {tick m s events final t} (walk : PolySailRun env.schedule tick m s events final t) :
      PhysicalPath env tick m s events final t
  | append {tick m mid final s t u a b} (first : PhysicalPath env tick m s a mid t)
      (last : PhysicalPath env (tick+a.length) mid t b final u) : PhysicalPath env tick m s (a ++ b) final u

private theorem transport_affine {sc into : BorrowScope} (eq : sc = into)
    (schedule : MemorySchedule into.protected) {anchor : Addr} {tick : Nat}
    {m final : Machine} {s t : CPU} {events : List (List Access)}
    (path : Crypto.BlsG2Affine.RISCV64.SailPath (eq.symm ▸ schedule) anchor tick m s events final t) :
    Crypto.BlsG2Affine.RISCV64.SailPath schedule anchor tick m s events final t := by
  cases eq
  exact path

theorem affine_actual {base : Addr} {c : Caller base} {serial actual t : CPU} {events : List (List Access)}
    (path : Crypto.BlsG2Affine.RISCV64.Native (affineInvocation (clip c)) (affineEntry (clip c).cpu) events t)
    (env : c.Environment) (tick : Nat) (seen : affineEntry (clip c).cpu = view (scope base c.cpu) serial)
    (same : BorrowAgreement (scope base c.cpu).protected serial actual)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine actual) :
    ∃ final out physical, PhysicalPath env tick machine actual events final out ∧
      Retirement c serial t events machine physical out final := by
  let child := affineInvocation (clip c)
  have ambient : child.ambient = scope base c.cpu := affineInvocation_scope (clip c)
  let schedule : MemorySchedule child.ambient.protected := ambient.symm ▸ env.schedule
  have ram : ∀ p, child.ambient.protected p → RAMWindow p 1 := by rw [ambient]; exact env.ram
  have eq : affineEntry (clip c).cpu = view child.ambient serial := by rw [ambient]; exact seen
  have agree : BorrowAgreement child.ambient.protected serial actual := by rw [ambient]; exact same
  obtain ⟨physical, final, out, raw, clipped, frame, sail, agrees, stable, related⟩ :=
    scheduled_full path schedule tick ram eq agree board state
  have pc : child.cpu.pc = Callee.affine.base base := child.pc
  have address : Crypto.BlsG2Affine.RISCV64.inverseBase child.cpu = inverseAddress base := by
    simp only [Crypto.BlsG2Affine.RISCV64.inverseBase, Crypto.BlsG2Affine.RISCV64.anchor, inverseAddress, pc]
  rw [address] at sail
  exact ⟨final, out, physical, .affine (transport_affine ambient env.schedule sail), ⟨.affine pc raw,
    by simpa only [ambient] using clipped, by simpa only [ambient] using frame,
    agrees, stable, by simpa only [ambient] using related⟩⟩

theorem Native.physical {base : Addr} {c : Caller base} {s t serial actual : CPU} {events}
    (path : Native (clip c) s events t) (env : c.Environment) (tick : Nat) {m : Machine}
    (seen : s = view (scope base c.cpu) serial)
    (related : BorrowAgreement (scope base c.cpu).protected serial actual) (board : ScalarBoard m)
    (start : StateAgrees m actual) :
    ∃ final out physical, PhysicalPath env tick m actual events final out ∧
      Retirement c serial t events m physical out final := by
  induction path generalizing tick m serial actual with
  | wrapper ctx path =>
    obtain ⟨final, out, physical, run, rest⟩ := wrapper_actual path ctx env tick seen related board start
    exact ⟨final, out, physical, .wrapper run, rest⟩
  | affine path => exact affine_actual path env tick seen related board start
  | bytes ctx path =>
    obtain ⟨final, out, physical, run, rest⟩ := path.retire_ambient ctx env tick seen related board start
    exact ⟨final, out, physical, .polynomial run, rest⟩
  | sign ctx path =>
    obtain ⟨final, out, physical, run, rest⟩ := sign_retire_ambient path ctx env tick seen related board start
    exact ⟨final, out, physical, .polynomial run, rest⟩
  | @append s t u a b _ _ first last =>
    obtain ⟨mid, out, physical, p, left⟩ := first tick seen related board start
    obtain ⟨final, result, endState, q, right⟩ :=
      last (tick+a.length) left.clipped left.related (board.of_system left.stable) left.agrees
    exact ⟨final, result, endState, .append p q, left.append right⟩

def AmbientScheduled {base : Addr} {c : Caller base} (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  (∃ final, PhysicalPath env 0 env.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final) ∧
  ∃ serial, FullPath base c.cpu c.cpu events serial ∧
    ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

structure AmbientResult {base : Addr} (c : Caller base) (out : CPU) : Prop where
  bytes : outputBytes out.mem (output c.cpu).base = reference (point c.cpu)
  status : out.reg 10#5 = 0#64
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  fixed : ∀ r ∈ ([3#5,4#5] : List Reg), out.reg r = c.cpu.reg r
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

theorem realize_ambient {base : Addr} (c : Caller base) (env : c.Environment) {s : CPU} {events}
    (run : Native (clip c) (clip c).cpu events s) (result : Result (clip c) s) :
    ∃ out, AmbientScheduled env events out ∧ AmbientResult c out := by
  obtain ⟨final, out, serial, execution, done⟩ :=
    run.physical env 0 rfl (BorrowAgreement.refl _ _) env.board env.initial
  have reg (r : Reg) : out.reg r = s.reg r := by
    rw [done.clipped, view_register]
    simp only [CPU.reg, done.related.registers]
  have pc : out.pc = s.pc := by rw [done.clipped]; exact done.related.pc.symm
  have bytes : outputBytes out.mem (output c.cpu).base = outputBytes s.mem (output (clip c).cpu).base := by
    rw [done.clipped]
    apply Vector.ext
    intro i fits
    simp only [outputBytes, Vector.getElem_ofFn, view_mem, restricted_read8]
    have inside := caller_region_contains_offset (output c.cpu) c.outputWindow.extent i fits
    exact congrArg UInt8.ofBitVec (read8_of_cell _ (done.related.memory _ (.inr (.inl inside))).symm)
  refine ⟨out, ⟨⟨final, execution, done.agrees, done.stable⟩, serial, done.raw, done.frame⟩,
    ⟨?_, (reg _).trans result.status, pc.trans result.pc, (reg _).trans result.stack,
      fun i => (reg _).trans (result.saved i), fun r h => (reg _).trans (result.fixed r h), ?_⟩⟩
  · exact bytes.trans (result.bytes.trans (congrArg reference (point_view _ _)))
  · intro p held away
    exact (done.related.memory p held).symm.trans (done.frame p away)

end Crypto.BlsG2Compress.RISCV64
