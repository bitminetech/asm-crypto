import Proofs.BlsSimpleSwu.RISCVAccess

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Memory Access)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def saveArea (s : CPU) := regionSlice (frame s) 2432 104
def lowerArea (s : CPU) := regionSlice (frame s) 0 2432

structure Context (origin current : CPU) : Prop where
  permissions : ∀ p, current.mem.perm p = origin.mem.perm p
  read : ∀ p n, origin.mem.canRead p n = true → current.mem.canRead p n = true
  shared : ∀ p, (scope origin).shared p → current.mem.cells p = origin.mem.cells p

structure Cursor (base : Addr) (origin current : CPU) (offset : Nat) : Prop where
  pc : current.pc = base + BitVec.ofNat 64 offset
  stack : current.reg 2#5 = workingStack origin
  outputPointer : current.reg 9#5 = (output origin).base
  inputPointer : current.reg 18#5 = (input origin).base
  table : current.reg 19#5 = (literalArea origin .table).base

structure LocalState (base : Addr) (origin current : CPU) (off : Nat) : Prop where
  cursor : Cursor base origin current off
  context : Context origin current
  saved : ∀ p, (saveArea origin).Contains p →
    current.mem.cells p = (execute capture origin).mem.cells p
  frame : ∀ p, ¬(frame origin).Contains p → current.mem.cells p = origin.mem.cells p

variable {base : Addr} {s t u : CPU} {c : Invocation base} {off : Nat}

theorem initial_context (s : CPU) : Context s s := ⟨fun _ => rfl, fun _ _ h => h, fun _ _ => rfl⟩

theorem Context.write (ctx : Context s t) (p : Addr) (n : Nat)
    (h : s.mem.canWrite p n = true) : t.mem.canWrite p n = true := by
  rw [Arm64.Memory.canWrite, allPerm_eq_of_perm ctx.permissions]
  exact h

theorem Context.access (ctx : Context s t) (a : Access)
    (allowed : a.permitted s.mem = true) : a.permitted t.mem = true := by
  cases a with
  | read p w =>
    simp only [Access.permitted, Bool.and_eq_true] at allowed ⊢
    exact ⟨allowed.1, ctx.read p w.bytes allowed.2⟩
  | fetch p n =>
    rw [Access.permitted, Arm64.Memory.canExec, allPerm_eq_of_perm ctx.permissions]
    exact allowed
  | write p w =>
    simp only [Access.permitted, Bool.and_eq_true] at allowed ⊢
    exact ⟨allowed.1, ctx.write p w.bytes allowed.2⟩

theorem Context.grants (ctx : Context c.cpu t) : ScopedPermissions (scope c.cpu) t.mem :=
  c.permissions.preserved ctx.permissions

theorem Context.encoded (ctx : Context c.cpu t) (i : Image) :
    Loaded i.bytes (i.address c.cpu) t.mem := by
  intro n inside
  have hit : (codeArea c.cpu i).Contains (i.address c.cpu + BitVec.ofNat 64 n) :=
    caller_region_contains_offset _ (c.validCode i) _ (by
      change n < byteLength i.bytes + 2
      omega)
  have same := ctx.shared _ (.inr (.inl ⟨i,hit⟩))
  exact (congrArg UInt8.ofBitVec (read8_of_cell _ same)).trans (c.encoded i n inside)

theorem Context.placed (ctx : Context c.cpu t) (i : Image) :
    ChunkCodePlacement i.bytes (i.address c.cpu) t.mem := by
  have h := c.placed i
  refine ⟨h.window, ?_, h.packed⟩
  rw [Arm64.Memory.canExec, allPerm_eq_of_perm ctx.permissions]
  exact h.executable

theorem Context.wrapper (ctx : Context c.cpu t) : CodeLoadedAt base t := by
  have loaded := ctx.encoded .wrapper
  change Loaded riscvInstructions c.cpu.pc t.mem at loaded
  rw [c.pc] at loaded
  refine ⟨loaded, ?_⟩
  intro n bound
  simp only [ctx.permissions]
  exact (wrapper_loaded c).readOnly n bound

theorem Context.executable (ctx : Context c.cpu t) : CodeGrants riscvInstructions base t := by
  have grant := wrapper_grants c.toResources
  refine ⟨grant.align, ?_⟩
  rw [Arm64.Memory.canExec, allPerm_eq_of_perm ctx.permissions]
  exact grant.executable

theorem Context.advance (ctx : Context s t) (perm : ∀ p, u.mem.perm p = t.mem.perm p)
    (read : ∀ p n, t.mem.canRead p n = true → u.mem.canRead p n = true)
    (keep : ∀ p, ¬(scope s).exclusive p → u.mem.cells p = t.mem.cells p)
    (apart : ∀ p, (scope s).exclusive p → ¬(scope s).shared p) : Context s u :=
  ⟨fun p => (perm p).trans (ctx.permissions p), fun p n h => read p n (ctx.read p n h),
    fun p hit => (keep p (fun h => apart p h hit)).trans (ctx.shared p hit)⟩

theorem LocalState.advance (h : LocalState base c.cpu t off) {next : Nat}
    (step : Cursor base c.cpu u next) (perm : ∀ p, u.mem.perm p = t.mem.perm p)
    (read : ∀ p n, t.mem.canRead p n = true → u.mem.canRead p n = true)
    (keep : ∀ p, ¬(lowerArea c.cpu).Contains p → u.mem.cells p = t.mem.cells p) :
    LocalState base c.cpu u next := by
  have frameOutside (p : Addr) (away : ¬(Crypto.BlsSimpleSwu.RISCV64.frame c.cpu).Contains p) : u.mem.cells p = t.mem.cells p :=
    keep p (fun hit => away (local_inside c.toResources 0 2432 (by decide) hit))
  have disjoint : (lowerArea c.cpu).Disjoint (saveArea c.cpu) :=
    local_disjoint c.toResources 0 2432 2432 104 (by decide) (by decide)
  exact ⟨step, h.context.advance perm read (fun p away => frameOutside p (fun x => away (.inr x))) c.separated,
    fun p hit => (keep p (fun other => disjoint p ⟨other,hit⟩)).trans (h.saved p hit),
    fun p away => (frameOutside p away).trans (h.frame p away)⟩

#print axioms initial_context
#print axioms Context.write
#print axioms Context.access
#print axioms Context.grants
#print axioms Context.encoded
#print axioms Context.placed
#print axioms Context.wrapper
#print axioms Context.executable
#print axioms Context.advance
#print axioms LocalState.advance

end Crypto.BlsSimpleSwu.RISCV64
