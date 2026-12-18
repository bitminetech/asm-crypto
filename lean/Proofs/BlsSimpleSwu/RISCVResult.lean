import Proofs.BlsSimpleSwu.RISCVView

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.BlsG2Uncompress.RISCV64 (Fixed)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFp6Mul.RISCV64 (view view_register view_pc view_mem)
open Crypto.BlsG1Uncompress.RISCV64 (sqrt_restricted_cell_exclusive)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)

variable {base : Addr} {s t a : CPU}

structure Resources.Environment {base : Addr} (c : Resources base) where
  schedule : MemorySchedule (scope c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  ram : ∀ p, (scope c.cpu).protected p → RAMWindow p 1

structure Result (c : Resources base) (out : CPU) : Prop where
  status : out.reg 10#5 = status (parameter c.cpu)
  returned : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  fixed : Fixed c.cpu out
  resultPoint : ∀ p, reference (parameter c.cpu) = some p → pointValue c.cpu out = p
  rejected : reference (parameter c.cpu) = none →
    ∀ p, (output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  readonly : ∀ p, (scope c.cpu).protected p → ¬(scope c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

theorem point_agreement (c : Resources base) (same : BorrowAgreement (scope c.cpu).protected s t) :
    pointValue c.cpu t = pointValue c.cpu s := by
  have valid := c.outputWindow.extent
  have pair (off : Nat) (fits : off + 96 ≤ 192) :
      let area := regionSlice (output c.cpu) off 96
      readPair t.mem area.base = readPair s.mem area.base := by
    apply congrArg BlsFp2Add.Coefficients.values
    apply read_pair_same (regionSlice_valid _ off 96 valid fits)
    intro p held
    exact (same.memory p (.inr (.inl (regionSlice_inside _ off 96 valid fits p held)))).symm
  have x := pair 0 (by decide)
  have y := pair 96 (by decide)
  simp only [regionSlice,BitVec.add_zero] at x y
  exact Prod.ext x y

theorem transport (c : Resources base) (result : SerialResult (clipped c) a)
    (fixed : Fixed (clipped c).cpu a) (seen : a = view (scope c.cpu) s)
    (same : BorrowAgreement (scope c.cpu).protected s t)
    (frame : ∀ p, ¬(scope c.cpu).exclusive p → s.mem.cells p = c.cpu.mem.cells p) :
    Result c t := by
  have reg (r : Crypto.RISCV64.Reg) : a.reg r = t.reg r := by
    rw [seen,view_register]; simp only [CPU.reg,same.registers]
  have pc : a.pc = t.pc := by rw [seen,view_pc,same.pc]
  have param : parameter (clipped c).cpu = parameter c.cpu := parameter_view _ _
  refine ⟨?_,pc.symm.trans result.returned,(reg _).symm.trans result.stack,
    fun i => (reg _).symm.trans (result.saved i),fun r h => (reg r).symm.trans (fixed r h),?_,?_,
    fun p hit away => (same.memory p hit).symm.trans (frame p away)⟩
  · rw [← reg,result.status,param]
  · intro point ok
    have good := result.resultPoint point (by rw [param]; exact ok)
    rw [point_agreement c same]
    rw [seen,pointValue,readPoint,pair_view,pair_view] at good
    exact good
  · intro bad p hit
    have owns : (scope c.cpu).exclusive p := .inl hit
    have old := result.rejected (by rw [param]; exact bad) p hit
    rw [seen,clipped_cpu,view_mem,view_mem,sqrt_restricted_cell_exclusive _ _ _ owns,
      sqrt_restricted_cell_exclusive _ _ _ owns] at old
    exact (same.memory _ (.inr owns)).symm.trans old

#print axioms point_agreement
#print axioms transport

end Crypto.BlsSimpleSwu.RISCV64
