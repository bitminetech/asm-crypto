import Proofs.BlsG2InSubgroup.ARMTables
import Proofs.BlsG2InSubgroup.ARMEntry

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2InSubgroup.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsG2InSubgroupImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG2Double (pointRegion readPoint decode)
open Crypto.BlsG2Mul (Holds Canonical)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def loc (s : State) := locations (s.readReg64 .x0) (s.sp-672#64) (s.sp-960#64)
def stack (s : State) := stackRegion s.sp 3488
def low : Callee → Nat
  | .signed => 2816
  | _ => 2528
def reserveSize (k : Callee) := 3488 - low k
def flagRegion (s : State) : Region := ⟨s.readReg64 .x1,8⟩
def frame (s : State) := stackRegion s.sp 96
def slot (s : State) (i : Slot) := pointRegion (loc s i)
def inputPoint (s : State) := decode (readPoint s.mem (loc s .input))

def scopeAt (base : Word) (s : State) : BorrowScope where
  shared p := (∃ i, (imageRegion base i).Contains p) ∨ constants base p ∨ (slot s .input).Contains p
  exclusive p := (stack s).Contains p ∨ (flagRegion s).Contains p

structure Resources (base : Word) where
  cpu : State
  pc : cpu.pc = base
  live : cpu.status = .Running
  aligned : cpu.spAligned = true
  alignedBase : base.toNat % 8 = 0
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  layout : Buffers (cpu.readReg64 .x0) (cpu.sp-672#64) (cpu.sp-960#64)
  available : 3488 ≤ cpu.sp.toNat
  flagValid : (flagRegion cpu).Valid
  flagAligned : (cpu.readReg64 .x1).toNat % 8 = 0
  flagApart : (stack cpu).Disjoint (flagRegion cpu)
  inStack : ∀ i, i ≠ .input → ∀ p, (slot cpu i).Contains p → (stack cpu).Contains p
  childApart : ∀ k i, (k = .signed → i ≠ .result) →
    (slice (stack cpu) (low k - usage k) (usage k)).Disjoint (slot cpu i)
  savedApart : ∀ i, (frame cpu).Disjoint (slot cpu i)
  code : ∀ i, (imageAt base i).CodeLoaded cpu.mem
  codeValid : ∀ i, (imageRegion base i).Valid
  separate : ∀ p, (scopeAt base cpu).exclusive p → ¬(scopeAt base cpu).shared p
  tables : LinkedTables base cpu.mem
  reads : ∀ i p, (slot cpu i).Contains p → cpu.mem.canRead p 1 = true
  pools : ∀ p, constants base p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stack cpu).Contains p → cpu.mem.canRead p 1 = true
  writes : ∀ p, (scopeAt base cpu).exclusive p → cpu.mem.canWrite p 1 = true
  canonical : Canonical cpu.mem (loc cpu .input)

structure Invocation (base : Word) extends Resources base where
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem

variable {base : Word} {s t : State} {e : Trace} {c : Invocation base}
theorem LinkedExecution.keeps_read {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (path : LinkedExecution base s events t) (p : Word) (n : Nat) (read : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  induction path with
  | nil => exact read
  | step allowed _ _ _ _ ih =>
    apply ih
    cases allowed with
    | localStep op => exact BlsFp6Mul.ARM64.local_readable _ op _ p n read
    | call => exact read
    | pure valid => simpa only [valid.keepsMemory] using read


structure Stable (c : Invocation base) (s : State) : Prop where
  perms : ∀ p, s.mem.perm p = c.cpu.mem.perm p
  readable : ∀ p n, c.cpu.mem.canRead p n = true → s.mem.canRead p n = true
  code : ∀ i, (imageAt base i).CodeLoaded s.mem
  outside : ∀ p, ¬(scopeAt base c.cpu).exclusive p → s.mem.cells p = c.cpu.mem.cells p

theorem Stable.tables (h : Stable c s) : Tables base s.mem :=
  c.tables s.mem (fun p a => by
    unfold Arm64.Memory.read8
    rw [h.outside p (fun e => c.separate p e (.inr (.inl a)))])

theorem Stable.writable (h : Stable c s) (p : Word) (a : (scopeAt base c.cpu).exclusive p) :
    s.mem.canWrite p 1 = true := by
  have granted := c.writes p a
  unfold Arm64.Memory.canWrite at *
  apply (allPerm_true_iff _ _ _ _).mpr
  intro i hi
  rw [h.perms]
  exact (allPerm_true_iff _ _ _ _).mp granted i hi

theorem stable (path : LinkedExecution base c.cpu e s)
    (same : ∀ p, ¬(scopeAt base c.cpu).exclusive p → s.mem.cells p = c.cpu.mem.cells p) : Stable c s :=
  ⟨path.keeps_permissions,LinkedExecution.keeps_read path,fun i => path.keeps_code (c.code i),same⟩

namespace Invocation
variable (c : Invocation base)

theorem stack_valid : (stack c.cpu).Valid :=
  Crypto.HMACSHA256.stackRegion_valid _ _ c.available

theorem frame_valid : (frame c.cpu).Valid :=
  Crypto.HMACSHA256.stackRegion_valid _ _ (Nat.le_trans (by decide : 96 ≤ 3488) c.available)

theorem frame_eq : frame c.cpu = slice (stack c.cpu) 3392 96 := by
  change Region.mk (c.cpu.sp-96#64) 96 = Region.mk (c.cpu.sp-3488#64+3392#64) 96
  congr 1
  bv_omega

theorem frame_inside (p : Word) (hit : (frame c.cpu).Contains p) : (stack c.cpu).Contains p := by
  rw [c.frame_eq] at hit
  exact slice_inside _ 3392 96 c.stack_valid (by change _ ≤ 3488; decide) (by decide) p hit

theorem frame_aligned : (c.cpu.sp-96#64) &&& 15#64 = 0#64 :=
  BlsG2Add.ARM64.aligned_sub c.cpu.sp 96#64 (beq_iff_eq.mp c.aligned) (by decide)

theorem saves (i : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp-96#64+BitVec.ofNat 64 (8 * i.val)) 8 = true :=
  caller_region_write _ _ c.frame_valid (fun p hit => c.writes p (.inl (c.frame_inside p hit)))
    _ _ (by change 8 * i.val + 8 ≤ 96; omega)
end Invocation

#print axioms stable
#print axioms Invocation.saves
end Crypto.BlsG2InSubgroup.ARM64
