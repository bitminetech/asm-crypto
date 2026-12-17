import Proofs.BlsClearCofactor.RISCVRetirement
import Proofs.BlsG2Uncompress.RISCVInvocation
import Proofs.BlsG2Uncompress.ARMChild

set_option maxRecDepth 24000
set_option maxHeartbeats 920000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun CheckedSailImage)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc restricted_read8 restricted_scope restore_replay)
open Crypto.BlsFpSqrt.RISCV64.Standard (restore_poly restore_power)
open Crypto.BlsFpInverse.RISCV64.Standard (restore_enclosing EnclosingSail native_borrowed_enclosing widen_placement)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell)

variable {sc : BorrowScope} {bytes : List (Array UInt8)}


open Crypto.BlsG2Double (readPoint)
open Crypto.BlsG1Uncompress.RISCV64 (sqrt_restricted_cell_exclusive)
open Crypto.BlsFp6Mul.RISCV64 (view_register restricted_read64)

open Crypto.BlsClearCofactor.RISCV64 (Retirement retire_ops retire_power retire_inverse)

/-- Preserve the segment witness and also expose each individual Sail retirement. -/
theorem Scheduled.retirement {env : MemorySchedule sc.protected} {tick : Nat} {m n : Machine}
    (path : Scheduled env tick m s events n t) : Retirement env tick m s events n t := by
  induction path with
  | nil => exact .nil ..
  | scalar run => exact retire_ops run
  | poly run => exact retire_ops run
  | power run => exact retire_power run
  | inverse run => exact retire_inverse run
  | append _ _ ih₁ ih₂ => exact ih₁.append ih₂

#print axioms Scheduled.retirement

def SailExecution {base : Addr} (c : Invocation base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final, Retirement env.schedule 0 env.machine c.cpu events final out ∧
    Scheduled env.schedule 0 env.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

structure ImageResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  result : SerialResult c.cpu out
  abi : SerialABI c.cpu out
  returned : out.pc = c.cpu.reg 1#5
  fixed : Fixed c.cpu out
  readonly : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p
  rollback : Crypto.BlsG2Uncompress.reference (callerBytes c.cpu) = none →
    ∀ p, (callerOutput c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p


private theorem aligned_link (p : Addr) (aligned : p.toNat % 2 = 0) : p &&& ~~~(1#64) = p := by
  have clear : p &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change p.toNat &&& (2 ^ 1 - 1) = 0
    exact (Nat.and_two_pow_sub_one_eq_mod _ _).trans aligned
  calc
    p &&& ~~~(1#64) = (p &&& ~~~(1#64)) ||| (p &&& 1#64) := by rw [clear, BitVec.or_zero]
    _ = p &&& (~~~(1#64) ||| 1#64) := by rw [BitVec.and_or_distrib_left]
    _ = p := by rw [BitVec.not_or_self, BitVec.and_allOnes]


theorem output_agreement (c : Invocation base) (same : BorrowAgreement (scope base c.cpu).protected s t) :
    readPoint t.mem (c.cpu.reg 11#5) = readPoint s.mem (c.cpu.reg 11#5) := by
  have valid : (callerOutput c.cpu).Valid := c.memory.outputValid
  have pair (off : Nat) (fits : off + 96 ≤ 288) :
      let area := Crypto.HMACSHA256.regionSlice (callerOutput c.cpu) off 96
      readFp2 t.mem area.base = readFp2 s.mem area.base := by
    apply Crypto.BlsG2Uncompress.ARM64.read_pair_same (Crypto.HMACSHA256.regionSlice_valid _ off 96 valid fits)
    intro p held
    exact (same.memory p (.inr (.inr (Crypto.HMACSHA256.regionSlice_inside _ off 96 valid fits p held)))).symm
  have x := pair 0 (by decide)
  have y := pair 96 (by decide)
  have z := pair 192 (by decide)
  simp only [Crypto.HMACSHA256.regionSlice, callerOutput, BitVec.add_zero] at x y z
  simp only [readPoint, x, y, z]

theorem transport (c : Invocation base) (result : SerialDone (proofView base c.cpu) a)
    (seen : a = view (scope base c.cpu) s)
    (same : BorrowAgreement (scope base c.cpu).protected s t)
    (frame : ∀ p, ¬(scope base c.cpu).exclusive p → s.mem.cells p = c.cpu.mem.cells p) :
    ImageResult c t := by
  have reg (r : Crypto.RISCV64.Reg) : a.reg r = t.reg r := by
    rw [seen, view_register]; simp only [CPU.reg, same.registers]
  have pc : a.pc = t.pc := by rw [seen, view_pc, same.pc]
  have abi := result.toSerialABI.view_origin.same_control pc reg
  refine ⟨⟨?_, (reg _).symm.trans result.stack, ?_⟩, abi, abi.address.trans (aligned_link _ c.returnAligned),
    fun r h => (reg r).symm.trans (result.fixed r h),
    fun p hit away => (same.memory p hit).symm.trans (frame p away), ?_⟩
  · rw [← reg, result.status, proofView, caller_view]
  · intro point ok
    have good := result.coordinates point (by rw [proofView, caller_view]; exact ok)
    rw [seen, proofView, view_register] at good
    rw [output_agreement c same]
    simpa only [readPoint, readFp2, readWords, view_mem, restricted_read64] using good
  · intro bad p hit
    have owns : (scope base c.cpu).exclusive p := .inr hit
    have old := result.rollback (by rw [proofView, caller_view]; exact bad) p hit
    rw [seen, proofView, view_mem, view_mem, sqrt_restricted_cell_exclusive _ _ _ owns,
      sqrt_restricted_cell_exclusive _ _ _ owns] at old
    exact (same.memory _ (.inr owns)).symm.trans old

theorem realize (c : Invocation base) (env : c.Environment)
    (path : Walk (proofView base c.cpu) events a) (result : SerialDone (proofView base c.cpu) a) :
    ∃ out, SailExecution c env events out ∧ ImageResult c out ∧ OwnedEvents (scope base c.cpu) events := by
  have owned := path.borrowed (restricted_scope (scope base c.cpu) c.cpu.mem)
  obtain ⟨raw, n, out, seen, frame, run, final, sys, agree⟩ :=
    path.retire (env := env.schedule) env.ram 0 (full := c.cpu) rfl (.refl _ _) env.board env.initial
  exact ⟨out, ⟨n, run.retirement, run, final, sys⟩, transport c result seen agree frame, owned⟩

theorem ambient_pair (c d : Invocation base) (env : c.Environment) (other : d.Environment)
    (same : PairedInput c.cpu d.cpu) :
    ∃ ev u v, ev.length ≤ instructionBound ∧ SailExecution c env ev u ∧ SailExecution d other ev v ∧
      ImageResult c u ∧ ImageResult d v ∧ OwnedEvents (scope base c.cpu) ev ∧
      OwnedEvents (scope base d.cpu) ev := by
  obtain ⟨left⟩ := c.start
  obtain ⟨right⟩ := d.start
  obtain ⟨_, _, _, len, p, q, x, y⟩ := serial_paired left right (same.project base)
  obtain ⟨u, first, l, a⟩ := realize c env (p.walk c.wrapper left) x
  obtain ⟨v, last, r, b⟩ := realize d other (q.walk d.wrapper right) y
  exact ⟨_, u, v, len, first, last, l, r, a, b⟩

#print axioms output_agreement
#print axioms transport
#print axioms realize
#print axioms ambient_pair

end Crypto.BlsG2Uncompress.RISCV64
