import Proofs.BlsG2Uncompress.RISCVRootStable
import Proofs.BlsG1Uncompress.RISCVSqrtStandardPair

set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.BlsFpInverse.RISCV64.Standard
open Crypto.BlsG1Uncompress.RISCV64 (sqrt_restricted_cell_exclusive)
open Crypto.Baseline Crypto.RISCV64.SailPort
open Crypto.BlsFpSqrt.RISCV64.Standard (restore_poly restore_power)
open Crypto.Poly1305.RISCV64 (Replay)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.BlsFpSqrt.ARM64.Restricted
  (view restrictMem restricted_scope restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_mem view_pc view_register)
open Crypto.BlsFpMul.RISCV64 (readLimbs)


-- Widen the inverse's caller view as in BlsFp2Inverse.RISCVFullInverse,
-- retaining its invocation so that a second enclosing call can schedule it.
private theorem widen_read {sc : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (grant : (restrictMem sc m).canRead p 1 = true) : m.canRead p 1 = true := by
  have canRead := ((Bool.and_eq_true _ _).mp grant).1
  have access := (allPerm_true_iff _ _ _ _).mp canRead 0 (by decide)
  have held : sc.protected p := (restricted_scope sc m).read p (by simpa using access)
  have inside : ∀ i < 1, sc.protected (p + BitVec.ofNat 64 i) := by
    intro i h
    have zero : i = 0 := by omega
    simpa [zero] using held
  rw [restricted_read inside] at grant
  exact grant

private theorem widen_write {sc : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (grant : (restrictMem sc m).canWrite p 1 = true) : m.canWrite p 1 = true := by
  have access := (allPerm_true_iff _ _ _ _).mp grant 0 (by decide)
  have owns := (restricted_scope sc m).write p (by simpa using access)
  have inside : ∀ i < 1, sc.exclusive (p + BitVec.ofNat 64 i) := by
    intro i h
    have zero : i = 0 := by omega
    simpa [zero] using owns
  rw [restricted_write inside] at grant
  exact grant

private def widen {base : Addr} {sc : BorrowScope} (c : Invocation base)
    (actual : CPU) (entryEq : c.cpu = view sc actual) : Invocation base := by
  have entryPC : c.cpu.pc = actual.pc := by rw [entryEq]; rfl
  have reg (r : Crypto.RISCV64.Reg) : c.cpu.reg r = actual.reg r := by rw [entryEq]; rfl
  have memory : c.cpu.mem = restrictMem sc actual.mem := by rw [entryEq]; rfl
  have left : inputArea c.cpu = inputArea actual := by unfold inputArea; rw [reg]
  have right : outputArea c.cpu = outputArea actual := by unfold outputArea; rw [reg]
  have stack : frame c.cpu = frame actual := by unfold frame; rw [reg]
  refine { c with
    cpu := actual
    pc := entryPC.symm.trans c.pc
    inverseCode := fun j fit => by simpa only [memory, restricted_read8] using c.inverseCode j fit
    inversePlacement := widen_placement (memory ▸ c.inversePlacement)
    powerCode := fun j fit => by simpa only [memory, restricted_read8] using c.powerCode j fit
    powerPlacement := widen_placement (memory ▸ c.powerPlacement)
    productCode := fun j fit => by simpa only [memory, restricted_read8] using c.productCode j fit
    productPlacement := widen_placement (memory ▸ c.productPlacement)
    input := left ▸ c.input
    output := right ▸ c.output
    stackRAM := by rw [← stack]; exact c.stackRAM
    returnAligned := by rw [← reg]; exact c.returnAligned
    stackAligned := by rw [← reg]; exact c.stackAligned
    stackAvailable := by rw [← reg]; exact c.stackAvailable
    disjoint := left ▸ right ▸ c.disjoint
    stackInput := left ▸ stack ▸ c.stackInput
    stackOutput := right ▸ stack ▸ c.stackOutput
    separated := by
      have equal : scope base c.cpu = scope base actual := by rw [entryEq]; rfl
      simpa only [equal] using c.separated
    inputRead := fun p h => widen_read (memory ▸ c.inputRead p (left.symm ▸ h))
    stackRead := fun p h => widen_read (memory ▸ c.stackRead p (stack.symm ▸ h))
    stackWrite := fun p h => widen_write (memory ▸ c.stackWrite p (stack.symm ▸ h))
    outputWrite := fun p h => widen_write (memory ▸ c.outputWrite p (right.symm ▸ h))
    exponentRead := fun p h => widen_read (memory ▸ c.exponentRead p h)
    oneRead := fun p h => widen_read (memory ▸ c.oneRead p h)
    poolRead := fun p h => widen_read (memory ▸ c.poolRead p h)
    exponentMatch := by simpa only [memory, readLimbs, restricted_read64] using c.exponentMatch
    oneMatch := by simpa only [memory, readLimbs, restricted_read64] using c.oneMatch
    poolMatch := by simpa only [memory, readLimbs, restricted_read64] using c.poolMatch
    inverseMatch := by simpa only [memory, restricted_read64] using c.inverseMatch
    inputReduced := by simpa only [inputValue, left, memory, readLimbs, restricted_read64] using c.inputReduced }


inductive InversePath (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | run {events t} (c : Invocation base) (path : Native c events t) : InversePath base c.cpu events t

private theorem owned_cell (sc : BorrowScope) (m : Arm64.Memory) (p : Addr)
    (h : sc.exclusive p) : (restrictMem sc m).cells p = m.cells p :=
  sqrt_restricted_cell_exclusive sc m p h

private theorem lift_powered {base : Addr} {sc : BorrowScope} (c : Invocation base)
    (wide : Invocation base) {a b : CPU} (entryEq : c.cpu = view sc wide.cpu) (endEq : a = view sc b) (effect : Powered c a)
    (power : Crypto.BlsFpPow.RISCV64.Standard.Native (powAt base) (powerEntry wide.cpu) events b)
    (outside : ∀ p, ¬sc.exclusive p → b.mem.cells p = (powerEntry wide.cpu).mem.cells p)
    (link : powerEntry c.cpu = view sc (powerEntry wide.cpu)) : Powered wide b := by
  have pc : b.pc = base + 50#64 := by simpa only [endEq, view_pc] using effect.pc
  have sp : b.reg 2#5 = wide.cpu.reg 2#5 - 112#64 := by
    simpa only [entryEq, endEq, view_register] using effect.stack
  have value : (readLimbs b.mem (outputArea wide.cpu).base).value = inverseValue wide.cpu := by
    simpa only [entryEq, endEq, inverseValue, inputValue, outputArea, inputArea, view_register,
      view_mem, readLimbs, restricted_read64] using effect.value
  refine ⟨pc, sp, value, fun p => (congrFun (power_stable power).permissions p).trans
    (prelude_permissions wide.cpu p), ?_, ?_⟩
  · intro p inside
    by_cases owned : sc.exclusive p
    · have same := effect.saved p (by rw [entryEq]; exact inside)
      rw [endEq, link, view_mem, view_mem, owned_cell _ _ _ owned,
        owned_cell _ _ _ owned] at same
      exact same
    · exact outside p owned
  · intro p away out
    by_cases owned : sc.exclusive p
    · have same := effect.frame p (by rw [entryEq]; exact away) (by rw [entryEq]; exact out)
      rw [endEq, entryEq, view_mem, view_mem, owned_cell _ _ _ owned,
        owned_cell _ _ _ owned] at same
      exact same
    · exact (outside p owned).trans (prelude_bytes wide p away)

private theorem lift_inverse_aux {base : Addr} {sc : BorrowScope} {c : Invocation base}
    {t : CPU} {events : List (List Access)} (path : Native c events t)
    (wide : Invocation base) (eq : c.cpu = view sc wide.cpu) :
    ∃ out, InversePath base wide.cpu events out ∧ t = view sc out ∧
      ∀ p, ¬sc.exclusive p → out.mem.cells p = wide.cpu.mem.cells p := by
  let s := wide.cpu
  cases path with
  | @call mid front middle back start power powered tail =>
    obtain ⟨before, introPath, beforeView, introFrame⟩ := restore_poly start s eq
    have reached := introPath.execution
    change before = Crypto.BlsFpInverse.RISCV64.Standard.entered s at reached
    subst before
    have aligned : s.pc.toNat % 2 = 0 := by rw [show s.pc = base from wide.pc]; exact wide.codeAligned
    have small : c.cpu.pc.toNat % 2 = 0 := c.pc.symm ▸ c.codeAligned
    have link : powerEntry c.cpu = view sc (powerEntry s) := by
      rw [← link_effect c.cpu small, ← link_effect s aligned, beforeView]
      rfl
    obtain ⟨after, powPath, afterView, powFrame⟩ := restore_power power (powerEntry s) link
    obtain ⟨out, tailPath, seen, frame⟩ := restore_poly tail after afterView
    have last := tailPath.execution
    change out = finished after at last
    subst out
    rw [show c.cpu.pc = s.pc by rw [eq]; rfl] at introPath
    rw [show mid.pc = after.pc by rw [afterView]; rfl] at tailPath
    have result := lift_powered c wide eq afterView powered powPath powFrame link
    refine ⟨_, .run wide (.call introPath powPath result tailPath), seen, ?_⟩
    intro p h
    have same := powFrame p h
    rw [← link_effect s aligned] at same
    exact (frame p h).trans (same.trans (introFrame p h))

theorem lift_inverse {base : Addr} {sc : BorrowScope} {c : Invocation base}
    {s t : CPU} {events : List (List Access)} (path : Native c events t) (eq : c.cpu = view sc s) :
    ∃ out, InversePath base s events out ∧ t = view sc out ∧
      ∀ p, ¬sc.exclusive p → out.mem.cells p = s.mem.cells p :=
  lift_inverse_aux path (widen c s eq) eq

#print axioms lift_inverse

end Crypto.BlsG2Uncompress.RISCV64
