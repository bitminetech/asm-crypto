import Proofs.KzgEvalToCoeff.RISCVReversalInvoke

set_option autoImplicit false

namespace Crypto.Kzg.EvalToCoeff.RISCV64

open Crypto.RISCV64 (Addr CPU Access Reg MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Poly1305.RISCV64 (Op Replay ScheduledExecution execute)
open Crypto.KzgBitReversal (arena address address_in_arena entries)
open Crypto.KzgBitReversal.RISCV64 (Result callCode run_call)

attribute [local irreducible] Crypto.KzgBitReversal.RISCV64.callCode

abbrev BitSail {P : Addr → Prop} (env : MemorySchedule P) :=
  OpSchedule polyInstruction Op.width Op.step Op.accesses env

private theorem reverse_decode (m : Machine) (idx : Nat) (profile : DecodeProfile m)
    (fits : idx < Crypto.KzgBitReversal.riscvInstructions.length) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions m idx := by
  apply kzgbitreversalDecodeAtStarts m profile idx
  rw [show checkedKzgBitReversalStarts = List.range Crypto.KzgBitReversal.riscvInstructions.length from (by decide +kernel)]
  exact List.mem_range.mpr fits

private theorem reverse_valid :
    (Crypto.KzgBitReversal.riscvInstructions.all fun chunk => (Crypto.Poly1305.RISCV64.decodeChunk chunk).any validPoly) = true := by
  decide +kernel

private theorem reverse_permission {base : Addr} {parent child : BorrowScope}
    {env : MemorySchedule parent.protected} (within : ∀ p, child.protected p → parent.protected p)
    {tick : Nat} {s out : CPU} {code : List Op} {events : List (List Access)}
    (run : ScheduledExecution Crypto.KzgBitReversal.riscvInstructions base (narrow env within) tick s code events out)
    (a : Access) (guarded : a.Within parent.protected) (grant : a.permitted s.mem = true) :
    a.permitted out.mem = true := by
  induction run with
  | nil => exact grant
  | @step tick before _ op code tail fetched grants later ih =>
    have eq := a.permitted_agrees before.mem (env.advance tick before) parent.protected
      (env.preserves tick before) guarded
    apply ih
    exact Crypto.AES128CTR.RISCV64.Op.permitted_after (.core op) (before.write (env.advance tick before))
      a (eq ▸ grant)

private theorem reverse_frame {base : Addr} {parent child : BorrowScope}
    {env : MemorySchedule parent.protected} (within : ∀ p, child.protected p → parent.protected p)
    {tick : Nat} {s out : CPU} {code : List Op} {events : List (List Access)}
    (run : ScheduledExecution Crypto.KzgBitReversal.riscvInstructions base (narrow env within) tick s code events out)
    (allowed : ∀ e ∈ events, ∀ a ∈ e, CallAccess child (memoryEvent a))
    (p : Addr) (held : parent.protected p) (outside : ¬child.exclusive p) :
    out.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step tick s t op code tail fetched grants later ih =>
    have laterCells := ih (fun e h => allowed e (List.mem_cons_of_mem _ h))
    have effect := core_frame child (s.write (env.advance tick s)) (.core op)
      (fun a hit => allowed _ List.mem_cons_self a hit) p outside
    exact laterCells.trans (effect.trans (env.preserves tick s p held).symm)

private def later {P : Addr → Prop} (env : MemorySchedule P) (offset : Nat) : MemorySchedule P where
  advance tick := env.advance (offset + tick)
  preserves tick := env.preserves (offset + tick)

private theorem unshift {P : Addr → Prop} {env : MemorySchedule P}
    {base : Addr} {offset tick : Nat} {s out : CPU} {ops : List Op} {events : List (List Access)}
    (path : ScheduledExecution Crypto.KzgBitReversal.riscvInstructions base (later env offset) tick s ops events out) :
    ScheduledExecution Crypto.KzgBitReversal.riscvInstructions base env (offset + tick) s ops events out := by
  induction path with
  | nil => exact .nil _ _
  | step fetched grants _ ih =>
    exact .step fetched grants (by simpa only [Nat.add_assoc] using ih)

private theorem reverse_schedule_sail {base : Addr} {child : BorrowScope} {env : MemorySchedule child.protected}
    {tick : Nat} {entry out : CPU} {ops : List Op} {events : List (List Access)} {actual : Machine}
    (path : ScheduledExecution Crypto.KzgBitReversal.riscvInstructions base env tick entry ops events out)
    (image : Crypto.Poly1305.RISCV64.loaded Crypto.KzgBitReversal.riscvInstructions base entry)
    (placement : ChunkCodePlacement Crypto.KzgBitReversal.riscvInstructions base entry.mem)
    (held : ∀ j < byteLength Crypto.KzgBitReversal.riscvInstructions + 2, child.protected (base + BitVec.ofNat 64 j))
    (ram : ∀ p, child.protected p → RAMWindow p 1)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess child (memoryEvent a))
    (board : ScalarBoard actual) (alive : StateAgrees actual entry) :
    ∃ final, BitSail env tick actual entry events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree actual final := by
  have executable (index : Nat) (u : CPU)
      (ready : u.mem.canExec base (byteLength Crypto.KzgBitReversal.riscvInstructions + 2) = true) :
      (env.advance index u).canExec base (byteLength Crypto.KzgBitReversal.riscvInstructions + 2) = true :=
    (canExec_cells_eq _ _ _ _ (fun j fit => env.preserves index u _ (held j fit))).symm.trans ready
  have facts := path.placement image placement (fun j fit => held j (by omega)) executable
    (fun e he a ha data => data_window_of_scope (rights e he a ha) ram data)
  exact path.to_sail facts reverse_valid reverse_decode board alive

section
variable {base : Addr} {s start mid entry : CPU} {c : Invocation base s} {env : Environment base s}
  {before roots secondEvents : List (List Access)} {m rootMachine actual : Machine}
  (first : FirstCall c env before m start) (root : RootsRun c env before m start roots rootMachine mid)
  (second : SecondCall (mid := mid) c env (before.length + roots.length) rootMachine secondEvents actual entry)

include first root second in
theorem SecondCall.reversal_protected :
    ∀ p, (Crypto.KzgBitReversal.RISCV64.scope (reversalBase base)
      (second.native_reversal first root).array entry).protected p → (scope base s).protected p := by
  rw [second.reversal_scope first root]
  exact reverse_protected base s

structure ReversalRun (trace : List (List Access)) (final : Machine) (out : CPU) : Prop where
  ran : BitSail (narrow env.schedule (second.reversal_protected first root))
    (before.length + roots.length + secondEvents.length) actual entry trace final out
  alive : StateAgrees final out
  system : SystemRegistersAgree actual final
  result : Result (second.native_reversal first root) out
  access : ∀ e ∈ trace, ∀ a ∈ e, CallAccess (reverseScope base s) (memoryEvent a)
  kept : ∀ p, (scope base s).protected p → ¬(poly s).Contains p → out.mem.cells p = entry.mem.cells p
  permission : ∀ a : Access, a.Within (scope base s).protected →
    a.permitted entry.mem = true → a.permitted out.mem = true
  nativeTrace : trace = Crypto.Poly1305.RISCV64.observations (callCode 12 32) entry
  bound : trace.length ≤ 2 + Crypto.KzgBitReversal.RISCV64.stepBound 12 32

include first root second in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4500000 in
theorem SecondCall.run_reversal : ∃ trace final out, ReversalRun first root second trace final out := by
  let call := second.native_reversal first root
  let offset := before.length + roots.length + secondEvents.length
  let child := narrow env.schedule (second.reversal_protected first root)
  let childEnv : call.Environment := {
    schedule := later child offset
    event := fun tick state => env.event (offset + tick) state
    permitted := fun tick state => by
      have rights := env.permitted (offset + tick) state
      exact ⟨fun p hit => rights.1 p (by
        have atChild := second.reversal_scope first root ▸ hit
        exact .inr (.inr atChild)),
        fun p hit => rights.2.1 p (second.reversal_protected first root p hit),
        fun p hit => rights.2.2.1 p (second.reversal_protected first root p hit),
        fun p hit => rights.2.2.2 p (second.reversal_protected first root p hit)⟩
  }
  obtain ⟨_, out, trace, replay, path, bound, result, access⟩ := run_call call childEnv
  have stepped : ScheduledExecution Crypto.KzgBitReversal.riscvInstructions (reversalBase base) child
      offset entry (callCode 12 32) trace out := by
    have lifted := unshift (env := child) (offset := offset) path
    simpa only [Nat.add_zero] using lifted
  have owns := Crypto.KzgBitReversal.RISCV64.code_held call
  have wrapperCode (j : Nat) (fit : j < byteLength Crypto.KzgBitReversal.riscvInstructions + 2) :=
    second.code_cell first root _ (caller_region_contains_offset _ c.reversalValid j fit)
  have placement : ChunkCodePlacement Crypto.KzgBitReversal.riscvInstructions (reversalBase base) entry.mem :=
    ⟨env.reversalPlacement.window, (canExec_cells_eq _ _ _ _ wrapperCode).trans env.reversalPlacement.executable,
      env.reversalPlacement.packed⟩
  obtain ⟨final, run, aligned, stable⟩ := reverse_schedule_sail stepped call.image placement owns
    (fun p h => env.ram p (second.reversal_protected first root p h)) access
    (env.board.of_system (first.stable.trans (root.stable.trans second.system))) second.alive
  refine ⟨trace, final, out, run, aligned, stable, result, ?_, ?_, reverse_permission (second.reversal_protected first root) stepped, replay.observations_eq, bound⟩
  · rw [← second.reversal_scope first root]
    exact access
  · intro p held outside
    exact reverse_frame (second.reversal_protected first root) stepped access p held (fun exclusive =>
      by
      have mapped : (reverseScope base s).exclusive p := by
        rw [← second.reversal_scope first root]
        exact exclusive
      exact outside mapped)

end
end Crypto.Kzg.EvalToCoeff.RISCV64
