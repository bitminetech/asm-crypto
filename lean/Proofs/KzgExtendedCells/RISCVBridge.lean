import Proofs.KzgExtendedCells.RISCVRun
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 40000
namespace Crypto.Kzg.ExtendedCells.RISCV64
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


structure Preserved (s : CPU) (m t : Arm64.Memory) : Prop where
  polyEq : ∀ p, (poly s).Contains p → t.cells p = m.cells p
  tableEq : ∀ p, (table s).Contains p → t.cells p = m.cells p
  outputEq : ∀ p, (output s).Contains p → t.cells p = m.cells p

open Crypto.RISCV64 (Width)
structure Step {base : Addr} {s : CPU} (env : Environment base s) (tick : Nat) (m : Machine)
    (u : CPU) (e : Trace) (n : Machine) (out : CPU) : Prop where
  path : SailWrapper env.schedule tick m u e n out
  access : Allowed base s e
  system : SystemRegistersAgree m n
  state : StateAgrees n out

variable {base : Addr} {s u v out : CPU} {env : Environment base s} {m n : Machine} {tick : Nat} {obs : Trace}
def Grants (base : Addr) (s u v : CPU) :=
  ∀ a : Access, a.Within (scope base s).protected → a.permitted u.mem = true → a.permitted v.mem = true

theorem move (c : Invocation base s) (env : Environment base s) (tick : Nat)
    (board : ScalarBoard m) (view : StateAgrees m u)
    (fixed : ∀ p, fixedRegion base s p → u.mem.cells p = s.mem.cells p)
    (path : Replay (images base) u obs v) (access : Allowed base s obs) :
    ∃ n out, Step env tick m u obs n out ∧ BorrowAgreement (scope base s).protected v out ∧
      Grants base s u out := by
  have after (j : Nat) (fit : j < byteLength riscvInstructions + 2) :
      u.mem.cells (base + BitVec.ofNat 64 j) = s.mem.cells (base + BitVec.ofNat 64 j) :=
    fixed _ (.inl (caller_region_contains_offset _ c.codeValid j fit))
  have loaded := (c.reload (u := u) fixed).1
  obtain ⟨out,ran,agreement⟩ := path.scheduled env.schedule tick (BorrowAgreement.refl _ _)
    (fun event seen a member => within_scope (access event seen a member))
    (fun r j inside => c.wrapper_held j (by cases r; change j < byteLength riscvInstructions at inside;omega))
  have placed : ChunkCodePlacement riscvInstructions base u.mem :=
    ⟨env.parentPlacement.window,(canExec_cells_eq _ _ _ _ after).trans env.parentPlacement.executable,
      env.parentPlacement.packed⟩
  obtain ⟨actual,positive,agreed,stable⟩ := scheduled_wrapper_sail ran loaded placed c.wrapper_held env.ram access board view
  exact ⟨actual,out,⟨positive,access,stable,agreed⟩,agreement,wrapper_permission ran⟩

theorem project (a : BorrowAgreement (scope base s).protected v out) (r : Reg) : out.reg r = v.reg r := by
  rw [CPU.reg,← a.registers];rfl

theorem fft_permissions {entry : Addr} (path : Fft.RISCV64.SailRun entry env.schedule tick m u obs n out) :
    Grants base s u out := by
  intro a within grant
  induction path with
  | nil => exact grant
  | @cons t _ _ _ before _ op _ _ _ _ _ _ _ _ ih =>
    apply ih
    have eq := a.permitted_agrees before.mem (env.schedule.advance t before) _ (env.schedule.preserves t before) within
    have ok : a.permitted (before.write (env.schedule.advance t before)).mem = true := eq ▸ grant
    cases op with
    | shiftLeft => exact ok
    | core inner =>
      cases inner
      · exact Crypto.AES128CTR.RISCV64.Op.permitted_after _ _ a ok
      · exact ok

structure Stable (base : Addr) (s u : CPU) : Prop where
  stack : u.reg 2#5 = s.reg 2#5 - 112#64
  gp : u.reg 3#5 = s.reg 3#5
  tp : u.reg 4#5 = s.reg 4#5
  saved : ∀ p, (saves s).Contains p → u.mem.cells p = (framed 0 s).mem.cells p
  fixed : ∀ p, fixedRegion base s p → u.mem.cells p = s.mem.cells p
  grants : Grants base s s u

theorem Stable.read (h : Stable base s u) (p : Addr) (held : (scope base s).protected p)
    (ok : s.mem.canRead p 1 = true) : u.mem.canRead p 1 = true := by
  have inside : (Access.read p .byte).Within (scope base s).protected := by
    intro i hi
    have z : i = 0 := by change i < 1 at hi;omega
    simpa [z] using held
  simpa [Access.permitted, Width.bytes, Nat.mod_one] using h.grants _ inside
    (by simpa [Access.permitted, Width.bytes, Nat.mod_one] using ok)

theorem Stable.through (h : Stable base s u) (c : Invocation base s)
    (a : BorrowAgreement (scope base s).protected v out) (grants : Grants base s u out)
    (sp : v.reg 2#5 = u.reg 2#5) (gp : v.reg 3#5 = u.reg 3#5) (tp : v.reg 4#5 = u.reg 4#5)
    (mem : v.mem = u.mem) : Stable base s out ∧ Preserved s u.mem out.mem := by
  have cells := a.memory
  rw [mem] at cells
  refine ⟨⟨(project a _).trans (sp.trans h.stack),(project a _).trans (gp.trans h.gp),
    (project a _).trans (tp.trans h.tp),?_,?_,fun i hi ok => grants i hi (h.grants i hi ok)⟩,⟨?_,?_,?_⟩⟩
  · exact fun p hit => (cells p (.inr (.inl (c.saves_inside p hit)))).symm.trans (h.saved p hit)
  · exact fun p hit => (cells p (.inl hit)).symm.trans (h.fixed p hit)
  · exact fun p hit => (cells p (.inr (.inr (.inr (.inl hit))))).symm
  · exact fun p hit => (cells p (.inr (.inr (.inl hit)))).symm
  · exact fun p hit => (cells p (.inr (.inr (.inr (.inr hit))))).symm
theorem Stable.write (h : Stable base s u) (p : Addr) (held : (scope base s).protected p)
    (ok : s.mem.canWrite p 1 = true) : u.mem.canWrite p 1 = true := by
  have inside : (Access.write p .byte).Within (scope base s).protected := by
    intro i hi
    have z : i = 0 := by change i < 1 at hi;omega
    simpa [z] using held
  simpa [Access.permitted, Width.bytes, Nat.mod_one] using h.grants _ inside
    (by simpa [Access.permitted, Width.bytes, Nat.mod_one] using ok)


end Crypto.Kzg.ExtendedCells.RISCV64
