import Proofs.KzgComputeCellsAndKzgProofs.RISCVFirst
import Proofs.KzgComputeCellsAndKzgProofs.RISCVSail
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 40000
namespace Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)
open Crypto.Kzg.Fft (Request Canonical)
open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement MemorySchedule memoryEvent reg_put)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Loaded Replay fragment_replay)
open Crypto.Baseline (BorrowScope CallAccess Region)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (near_call_reg)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (DataGrants observations)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell canExec_cells_eq)
open Crypto.Keccak256 (byteLength)



open Crypto.Baseline (AccessEvent EnvironmentAccess)
abbrev Trace := List (List Access)
def Allowed (rom : Crypto.Baseline.Region → Prop) (base : Addr) (s : CPU) (size : Nat) (es : Trace) :=
  ∀ e ∈ es, ∀ a ∈ e, CallAccess (scope rom base s size) (memoryEvent a)

structure Environment (rom : Crypto.Baseline.Region → Prop) (base : Addr) (s : CPU) (size : Nat) where
  schedule : MemorySchedule (scope rom base s size).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope rom base s size) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine s
  ram : ∀ p, (scope rom base s size).protected p → RAMWindow p 1

def fixedRegion (base : Addr) (s : CPU) (p : Addr) := (codeRegion base).Contains p
theorem Invocation.codeValid {base : Addr} {s : CPU} {size : Nat} (c : Invocation rom base s size) :
    (codeRegion base).Valid := c.mapping.constantsValid _ (.inl rfl)

open Crypto.RISCV64 (Width)
structure Step {base : Addr} {s : CPU} {size : Nat} (env : Environment rom base s size) (tick : Nat) (m : Machine)
    (u : CPU) (e : Trace) (n : Machine) (out : CPU) : Prop where
  path : SailWrapper env.schedule tick m u e n out
  access : Allowed rom base s size e
  system : SystemRegistersAgree m n
  state : StateAgrees n out

variable {base : Addr} {s u v out : CPU} {size : Nat} {env : Environment rom base s size} {m n : Machine} {tick : Nat} {obs : Trace}
def Grants (rom : Crypto.Baseline.Region → Prop) (base : Addr) (size : Nat) (s u v : CPU) :=
  ∀ a : Access, a.Within (scope rom base s size).protected → a.permitted u.mem = true → a.permitted v.mem = true

theorem Invocation.wrapper_held {base : Addr} {s : CPU} {size : Nat} (c : Invocation rom base s size)
    (j : Nat) (inside : j < byteLength riscvInstructions + 2) :
    (scope rom base s size).protected (base + BitVec.ofNat 64 j) :=
  .inl (.inr (.inr ⟨_,.inl rfl,caller_region_contains_offset _ c.codeValid j inside⟩))

private theorem extended_permission (op : Crypto.X25519.Invert.RISCV64.Op) (s : CPU)
    (a : Access) (granted : a.permitted s.mem = true) : a.permitted (op.step s).mem = true := by
  cases op with
  | shiftRight => exact granted
  | core inner => exact Crypto.AES128CTR.RISCV64.Op.permitted_after inner s a granted

theorem wrapper_permission {base : Addr} {P : Addr → Prop} {env : MemorySchedule P} {s out : CPU}
    {tick : Nat} {obs : List (List Access)}
    (run : Crypto.RISCV64.Linked.Scheduled (images base) env tick s obs out)
    (a : Access) (within : a.Within P) (grant : a.permitted s.mem = true) : a.permitted out.mem = true := by
  induction run with
  | nil => exact grant
  | @step tick before _ tag op tail fetched granted next ih =>
    have eq := a.permitted_agrees before.mem (env.advance tick before) P (env.preserves tick before) within
    exact ih (extended_permission op _ a (eq ▸ grant))

theorem Invocation.reload (c : Invocation rom base s size)
    (fixed : ∀ p, fixedRegion base s p → u.mem.cells p = s.mem.cells p) :
    Loaded (images base) u.mem ∧ CodeGrants riscvInstructions base u := by
  have code : Loaded (images base) u.mem := by
    constructor
    · rintro ⟨⟩ j fits
      change UInt8.ofBitVec (u.mem.read8 (base + BitVec.ofNat 64 j)) = _
      have fixedHeld : fixedRegion base s (base + BitVec.ofNat 64 j) :=
        (caller_region_contains_offset _ c.codeValid j (by change j < byteLength riscvInstructions at fits; change j < byteLength riscvInstructions + 2; omega))
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ (fixed _ fixedHeld))).trans
        (c.parent_loaded.bytes () j fits)
    · rintro ⟨⟩ j fits
      have fixedHeld : fixedRegion base s (base + BitVec.ofNat 64 j) :=
        (caller_region_contains_offset _ c.codeValid j (by change j < byteLength riscvInstructions at fits; change j < byteLength riscvInstructions + 2; omega))
      have eq := fixed _ fixedHeld
      change (((u.mem.perm (base + BitVec.ofNat 64 j)).w && !(u.mem.perm (base + BitVec.ofNat 64 j)).x) = false)
      simp only [Arm64.Memory.perm, eq]
      exact c.parent_loaded.readOnly () j fits
  have executable : CodeGrants riscvInstructions base u := by
    refine ⟨c.image.align, ?_⟩
    apply (canExec_cells_eq _ _ _ _ (fun j fits => fixed _ (
      (caller_region_contains_offset _ c.codeValid j (by change j < byteLength riscvInstructions + 2; omega))))).trans
    exact c.wrapper_exec.executable
  exact ⟨code,executable⟩

theorem move (c : Invocation rom base s size) (env : Environment rom base s size) (tick : Nat)
    (board : ScalarBoard m) (view : StateAgrees m u)
    (fixed : ∀ p, fixedRegion base s p → u.mem.cells p = s.mem.cells p)
    (path : Replay (images base) u obs v) (access : Allowed rom base s size obs) :
    ∃ n out, Step env tick m u obs n out ∧ BorrowAgreement (scope rom base s size).protected v out ∧
      Grants rom base size s u out := by
  have after (j : Nat) (fit : j < byteLength riscvInstructions + 2) :
      u.mem.cells (base + BitVec.ofNat 64 j) = s.mem.cells (base + BitVec.ofNat 64 j) :=
    fixed _ (caller_region_contains_offset _ c.codeValid j fit)
  have loaded := (c.reload (u := u) fixed).1
  obtain ⟨out,ran,agreement⟩ := path.scheduled env.schedule tick (BorrowAgreement.refl _ _)
    (fun event seen a member => within_scope (access event seen a member))
    (fun r j inside => c.wrapper_held j (by cases r; change j < byteLength riscvInstructions at inside;omega))
  have placed : ChunkCodePlacement riscvInstructions base u.mem :=
    ⟨c.image.placement.window,(canExec_cells_eq _ _ _ _ after).trans c.image.placement.executable,
      c.image.placement.packed⟩
  obtain ⟨actual,positive,agreed,stable⟩ := scheduled_wrapper_sail ran loaded placed c.wrapper_held env.ram access board view
  exact ⟨actual,out,⟨positive,access,stable,agreed⟩,agreement,wrapper_permission ran⟩

theorem project (a : BorrowAgreement (scope rom base s size).protected v out) (r : Reg) : out.reg r = v.reg r := by
  rw [CPU.reg,← a.registers];rfl

end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
