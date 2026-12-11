import Proofs.BlsG1Affine.RISCVFieldSchedule

namespace Crypto.BlsG1Affine.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (Replay SailRun)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq read8_of_cell)
open Crypto.BlsFpMul.RISCV64.StandardCall (stagedCode operand_forms sail_certificate)
open Crypto.BlsFpInverse.RISCV64.Standard (schedule_owned_segment)
open Crypto.Keccak256 (byteLength)

inductive Native {base : Addr} (c : Invocation base) :
    CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : Native c s [] s
  | segment {i : Image} {s t : CPU} {events : List (List Access)}
      (entry : Context c s) (ordinary : i = .wrapper)
      (path : Replay i.bytes (i.address c.cpu) s events t) : Native c s events t
  | inverse {s t : CPU} {off : Nat} {events : List (List Access)}
      (entry : Entered c.cpu s inverseSite off) (ctx : Context c s) (even : off % 2 = 0)
      (canonical : reduced (read (layout c.cpu) s.mem (.input 2)))
      (path : Crypto.BlsFpInverse.RISCV64.Standard.Native (inverse_invocation c entry ctx even canonical) events t) :
    Native c s events t
  | multiply {s t : CPU} {events : List (List Access)} (ctx : Context c s)
      (pc : s.pc = multiplyBase c.cpu)
      (run : Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpMul.Standard.riscvInstructions s.pc s stagedCode events t) :
      Native c s events t
  | append {s mid t : CPU} {head rest : List (List Access)}
      (first : Native c s head mid) (last : Native c mid rest t) : Native c s (head ++ rest) t

inductive SailPath {authority : BorrowScope} (env : MemorySchedule authority.protected) (base : Addr) :
    Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | nil (tick : Nat) (m : Machine) (s : CPU) : SailPath env base tick m s [] m s
  | segment {tick : Nat} {start final : Machine} {s t : CPU} {events : List (List Access)}
      (retired : SailRun env tick start s events final t) : SailPath env base tick start s events final t
  | inverse {tick : Nat} {start final : Machine} {s t : CPU} {events : List (List Access)}
      (retired : InverseSchedule env (inverseAt base) tick start s events final t) :
    SailPath env base tick start s events final t
  | multiply {tick : Nat} {start final : Machine} {s t : CPU} {events : List (List Access)}
      (retired : Crypto.BlsFpPow.RISCV64.Standard.ProductSail env tick start s events final t) :
      SailPath env base tick start s events final t
  | append {tick : Nat} {start middle final : Machine} {s mid t : CPU} {head rest : List (List Access)}
      (first : SailPath env base tick start s head middle mid)
      (last : SailPath env base (tick + head.length) middle mid rest final t) :
    SailPath env base tick start s (head ++ rest) final t

theorem image_held {base : Addr} (c : Invocation base) (i : Image) (off : Nat)
    (valid : off < byteLength i.bytes + 2) :
    c.ambient.protected (i.address c.cpu + BitVec.ofNat 64 off) :=
  c.ambientIncludes _ (.inl (.inl ⟨i, caller_region_contains_offset (i.region c.cpu) (c.placement i).window.noWrap off valid⟩))

theorem Native.borrowed {base : Addr} {c : Invocation base} {s t : CPU} {events}
    (path : Native c s events t) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess c.ambient (memoryEvent a) := by
  induction path with
  | nil => simp
  | segment ctx _ run => exact run.borrowed_accesses (c.permissions.preserved ctx.permissions)
  | inverse entry ctx even canonical run =>
    exact inverse_borrowed run (inverse_held c entry) (c.permissions.preserved ctx.permissions)
  | multiply ctx _ run => exact run.borrowed_accesses (c.permissions.preserved ctx.permissions)
  | append _ _ first last =>
    intro e belongs a included
    exact (List.mem_append.mp belongs).elim
      (fun head => first e head a included) (fun rest => last e rest a included)

private theorem realize_segment {base : Addr} {c : Invocation base} {i : Image} {s t initial : CPU}
    {events : List (List Access)} (path : Replay i.bytes (i.address c.cpu) s events t)
    (ordinary : i = .wrapper) (ctx : Context c s)
    (env : MemorySchedule c.ambient.protected) (tick : Nat)
    (agree : BorrowAgreement c.ambient.protected s initial)
    (ram : ∀ p, c.ambient.protected p → RAMWindow p 1)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine initial) :
    ∃ final out, SailRun env tick machine initial events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement c.ambient.protected t out := by
  have held := image_held c i
  have permissions := c.permissions.preserved ctx.permissions
  have borrowed := path.borrowed_accesses permissions
  obtain ⟨out, scheduled, related⟩ := path.scheduled env tick agree
    (fun e he a ha => within_scope (borrowed e he a ha)) (fun j h => held j (by omega))
  subst i
  have checked := wrapper_sail
  have code : ScheduledCode env Image.wrapper.bytes (Image.wrapper.address c.cpu) initial := by
    refine ⟨?_, ⟨(c.placement .wrapper).window, ?_, checked.packed⟩, fun off fits => held off (by omega), ?_⟩
    · intro j fits
      have same := agree.memory _ (held j (by omega))
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ same.symm)).trans (ctx.mapped.code .wrapper j fits)
    · have same (j : Nat) (fits : j < byteLength Image.wrapper.bytes + 2) := agree.memory _ (held j fits)
      exact (canExec_cells_eq _ _ _ _ same).symm.trans (ctx.mapped.exec .wrapper)
    · intro pos cpu exec
      have same (j : Nat) (fits : j < byteLength Image.wrapper.bytes + 2) := env.preserves pos cpu _ (held j fits)
      exact (canExec_cells_eq _ _ _ _ same).symm.trans exec
  obtain ⟨m, retired, matchesOut, stable⟩ := scheduled.to_sail checked code ram borrowed board state
  exact ⟨m, out, retired, matchesOut, stable, related⟩

set_option maxHeartbeats 4000000 in
theorem Native.scheduled {base : Addr} {c : Invocation base} {s t : CPU} {events}
    (path : Native c s events t) (env : MemorySchedule c.ambient.protected)
    (ram : ∀ p, c.ambient.protected p → RAMWindow p 1)
    (tick : Nat) {machine : Machine} {current : CPU}
    (board : ScalarBoard machine) (state : StateAgrees machine current)
    (agree : BorrowAgreement c.ambient.protected s current) :
    ∃ final out, SailPath env c.cpu.pc tick machine current events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement c.ambient.protected t out := by
  induction path generalizing tick machine current with
  | nil => exact ⟨machine, current, .nil _ _ _, state, fun _ _ => rfl, agree⟩
  | segment ctx ordinary run =>
    obtain ⟨m, out, retired, machineView, system, related⟩ :=
      realize_segment run ordinary ctx env tick agree ram board state
    exact ⟨m, out, .segment retired, machineView, system, related⟩
  | inverse entry ctx even canonical run =>
    obtain ⟨m, out, retired, machineView, system, related⟩ :=
      retire_inverse run (inverse_held c entry) (c.permissions.preserved ctx.permissions) env tick agree ram board state
    exact ⟨m, out, .inverse retired, machineView, system, related⟩
  | @multiply start finish trace ctx pc run =>
    have rights := run.borrowed_accesses (c.permissions.preserved ctx.permissions)
    have holds (i : Nat) (fit : i < byteLength Crypto.BlsFpMul.Standard.riscvInstructions + 2) :
        c.ambient.protected (start.pc + BitVec.ofNat 64 i) := by
      rw [pc]
      exact image_held c .multiply i fit
    have code := ctx.mapped.code .multiply
    have placed := ctx.placement .multiply
    change Crypto.Poly1305.RISCV64.loaded Crypto.BlsFpMul.Standard.riscvInstructions (multiplyBase c.cpu) start at code
    change ChunkCodePlacement Crypto.BlsFpMul.Standard.riscvInstructions (multiplyBase c.cpu) start.mem at placed
    obtain ⟨m, out, retired, view, stable, relation⟩ :=
      schedule_owned_segment (env := env) run (pc.symm ▸ code) (pc.symm ▸ placed) holds rights
        (fun e seen a present kind => data_window_of_scope (rights e seen a present) ram kind)
        tick agree operand_forms sail_certificate board state
    exact ⟨m, out, .multiply retired, view, stable, relation⟩
  | @append s mid t first second _ _ ihFirst ihLast =>
    obtain ⟨m, now, pathA, stateA, systemA, relatedA⟩ := ihFirst tick board state agree
    obtain ⟨finish, out, pathB, stateB, systemB, relatedB⟩ :=
      ihLast (tick + first.length) (board.of_system systemA) stateA relatedA
    exact ⟨finish, out, .append pathA pathB, stateB, systemA.trans systemB, relatedB⟩

end Crypto.BlsG1Affine.RISCV64
