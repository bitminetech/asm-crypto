import Proofs.BlsG1Compress.RISCVPrefix

namespace Crypto.BlsG1Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded SailRun)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm within_scope)
open Crypto.ARM64.Imported (allPerm_true_iff canExec_cells_eq read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.Poly1305.RISCV64 (CodeGrants)

structure Context {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  loaded : ∀ i : Image, Loaded i.bytes (i.address base c.cpu) s.mem
  executable : ∀ i : Image, s.mem.canExec (i.address base c.cpu) (byteLength i.bytes + 2) = true
  permission : ∀ p, s.mem.perm p = c.cpu.mem.perm p
  allowed : ∀ a : Access, a.permitted c.cpu.mem = true → a.permitted s.mem = true
  constants : ∀ p, constantsMember base c.cpu p → s.mem.cells p = c.cpu.mem.cells p
  input : ∀ p, (input c.cpu).Contains p → s.mem.cells p = c.cpu.mem.cells p

theorem context_initial {base : Addr} (c : Invocation base) : Context c c.cpu :=
  ⟨c.loaded, fun i => (c.placement i).executable, fun _ => rfl, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Context.place {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) (i : Image) :
    ChunkCodePlacement i.bytes (i.address base c.cpu) s.mem :=
  ⟨(c.placement i).window, ctx.executable i, (c.placement i).packed⟩

theorem Context.authority {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) :
    ScopedPermissions (scope base c.cpu) s.mem := c.permissions.preserved ctx.permission

theorem Context.code_grant {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) (i : Image) :
    CodeGrants i.bytes (i.address base c.cpu) s := by
  refine ⟨c.codeAligned i, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  exact fun j fit => (allPerm_true_iff _ _ _ _).mp (ctx.executable i) j (by omega)

theorem Context.canRead {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s)
    (p : Addr) (allow : c.cpu.mem.canRead p 1 = true) : s.mem.canRead p 1 = true := by
  have was : (Access.read p .byte).permitted c.cpu.mem = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using allow
  simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using ctx.allowed (.read p .byte) was

theorem Context.canWrite {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s)
    (p : Addr) (allow : c.cpu.mem.canWrite p 1 = true) : s.mem.canWrite p 1 = true := by
  have was : (Access.write p .byte).permitted c.cpu.mem = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using allow
  simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using ctx.allowed (.write p .byte) was

private theorem Context.step {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) (op : Op)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true) : Context c (op.step s) := by
  have perms := op.permissions s
  have preserves (p : Addr) (readonly : ¬(scope base c.cpu).exclusive p) : (op.step s).mem.cells p = s.mem.cells p := by
    apply op.protected_cell s p allowed
    cases possible : (s.mem.perm p).w && !(s.mem.perm p).x
    · rfl
    · exact (readonly (ctx.authority.write p possible)).elim
  refine ⟨?_, ?_, fun p => (perms p).trans (ctx.permission p),
    fun a h => Op.permitted_after op s a (ctx.allowed a h), ?_, ?_⟩
  · intro i off fit
    let p := i.address base c.cpu + BitVec.ofNat 64 off
    have enabled : (s.mem.perm p).x = true := (allPerm_true_iff _ _ _ _).mp (ctx.executable i) off (by omega)
    have untouched := op.protected_cell s p allowed (by simp [enabled])
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ untouched)).trans (ctx.loaded i off fit)
  · intro i
    simp only [Arm64.Memory.canExec, allPerm_eq_of_perm perms (·.x)]
    exact ctx.executable i
  · intro p hit
    exact (preserves p (fun wrote => c.noConstantWrite p wrote hit)).trans (ctx.constants p hit)
  · intro p hit
    have apart : ¬(scope base c.cpu).exclusive p := fun h => h.elim
      (fun out => c.disjoint p ⟨hit, out⟩) (fun stack => c.stackInput p ⟨stack, hit⟩)
    exact (preserves p apart).trans (ctx.input p hit)

theorem Context.advance {base : Addr} {c : Invocation base} {s t : CPU} {bytes : List (Array UInt8)} {address : Addr}
    {events : List (List Access)} (ctx : Context c s) (run : Replay bytes address s events t) : Context c t := by
  induction run with
  | nil => exact ctx
  | step _ allowed _ ih => exact ih (ctx.step _ allowed)

theorem Context.advancePoly {base : Addr} {c : Invocation base} {s t : CPU}
    {bytes : List (Array UInt8)} {address : Addr} {operations : List Crypto.Poly1305.RISCV64.Op}
    {events : List (List Access)} (ctx : Context c s)
    (run : Crypto.Poly1305.RISCV64.Replay bytes address s operations events t) : Context c t := by
  induction run with
  | nil => exact ctx
  | step _ allowed _ ih => exact ih (ctx.step (.core _) allowed)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
theorem wrapper_retire {base : Addr} {c : Invocation base} {s t initial : CPU} {events : List (List Access)}
    (path : Replay riscvInstructions base s events t) (ctx : Context c s) (env : c.Environment) (tick : Nat)
    (same : BorrowAgreement (scope base c.cpu).protected s initial)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine initial) :
    ∃ final out, SailRun env.schedule tick machine initial events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement (scope base c.cpu).protected t out := by
  have held (j : Nat) (fits : j < byteLength riscvInstructions + 2) :
      (scope base c.cpu).protected (base+BitVec.ofNat 64 j) := code_held c .wrapper j fits
  have borrowed := path.borrowed_accesses ctx.authority
  obtain ⟨out, scheduled, related⟩ := path.scheduled env.schedule tick same
    (fun e he a ha => within_scope (borrowed e he a ha)) (fun j h => held j (by omega))
  have rest := ctx.place .wrapper
  have code : ScheduledCode env.schedule riscvInstructions base initial := by
    refine ⟨?_, ⟨rest.window, ?_, rest.packed⟩, fun off fits => held off (by omega), env.executable .wrapper⟩
    · intro j fits
      have cell := same.memory _ (held j (by omega))
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ cell.symm)).trans (ctx.loaded .wrapper j fits)
    · have h (j : Nat) (fits : j < byteLength riscvInstructions + 2) := same.memory _ (held j fits)
      exact (canExec_cells_eq _ _ _ _ h).symm.trans rest.executable
  obtain ⟨m, retired, final, stable⟩ := scheduled.to_sail wrapper_sail code env.ram borrowed board state
  exact ⟨m, out, retired, final, stable, related⟩

end Crypto.BlsG1Compress.RISCV64
