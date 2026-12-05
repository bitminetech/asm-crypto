import Proofs.KzgDomain.RISCVReversalInvoke

set_option autoImplicit false

namespace Crypto.Kzg.Domain.RISCV64

open Crypto.RISCV64 (Addr CPU Access Reg MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Poly1305.RISCV64 (Op Replay ScheduledExecution execute)
open Crypto.KzgBitReversal (arena address address_in_arena entries)
open Crypto.KzgBitReversal.RISCV64 (Result Invocation.Environment invocationCode invocation_replay
  serial_call invocation_bound invocation_registers savedRegs)

attribute [local irreducible] Crypto.KzgBitReversal.RISCV64.invocationCode

abbrev BitSail {P : Addr → Prop} (env : MemorySchedule P) :=
  OpSchedule polyInstruction Op.width Op.step Op.accesses env

private theorem reverse_decode (m : Machine) (idx : Nat) (profile : DecodeProfile m)
    (fits : idx < Crypto.KzgBitReversal.riscvInstructions.length) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions m idx := by
  apply kzgBitReversalDecode m profile idx
  rw [show kzgBitReversalStarts = List.range Crypto.KzgBitReversal.riscvInstructions.length from (by decide +kernel)]
  exact List.mem_range.mpr fits

private theorem reverse_valid :
    (Crypto.KzgBitReversal.riscvInstructions.all fun chunk => (Crypto.Poly1305.RISCV64.decodeChunk chunk).any validPoly) = true := by
  decide +kernel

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

private theorem scheduled_result {base : Addr} (call : Crypto.KzgBitReversal.RISCV64.Invocation base)
    {out : CPU}
    (agreement : BorrowAgreement (Crypto.KzgBitReversal.RISCV64.scope base call.array).protected
      (execute (invocationCode call.bits call.stride) call.cpu) out)
    (frame : ∀ p, (Crypto.KzgBitReversal.RISCV64.scope base call.array).protected p →
      ¬call.array.Contains p → out.mem.cells p = call.cpu.mem.cells p) :
    Result call out := by
  have effect := serial_call call.bits call.stride call.cpu call.bitsFit call.stride_fits call.multiple
    call.extent_fits call.sizeArg call.lengthArg
  refine ⟨?_, ?_, ?_, frame⟩
  · rw [← effect.values]
    funext i j
    let p := address (call.cpu.reg 10#5) i j
    exact read8_of_cell p (agreement.memory p (.inr (address_in_arena call.extent i j))).symm
  · exact agreement.pc.symm.trans (effect.returns.trans (Crypto.Poly1305.RISCV64.align_link _ call.link))
  · intro r saved
    have same : out.reg r = (execute (invocationCode call.bits call.stride) call.cpu).reg r := by
      unfold CPU.reg
      rw [agreement.registers]
    exact same.trans (invocation_registers _ _ _ r saved)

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

structure ReversalRun (trace : List (List Access)) (final : Machine) (out : CPU) : Prop where
  ran : BitSail (narrow env.schedule (reverse_protected base s)) (before.length + roots.length + secondEvents.length) actual entry trace final out
  alive : StateAgrees final out
  system : SystemRegistersAgree actual final
  result : Result (second.native_reversal first root) out
  access : ∀ e ∈ trace, ∀ a ∈ e, CallAccess (reverseScope base s) (memoryEvent a)
  kept : ∀ p, (scope base s).protected p → ¬(table s).Contains p → out.mem.cells p = entry.mem.cells p
  nativeTrace : trace = Crypto.Poly1305.RISCV64.observations (invocationCode 12 32) (reverseView base s entry)
  bound : trace.length ≤ Crypto.KzgBitReversal.RISCV64.stepBound 12 32

include first root second in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4500000 in
theorem SecondCall.run_reversal : ∃ trace final out, ReversalRun first root second trace final out := by
  let call := second.native_reversal first root
  let serial := execute (invocationCode call.bits call.stride) call.cpu
  have arr : call.array = table s := by
    change arena ((reverseView base s entry).reg 10#5) 12 32 = _
    rw [second.reverse_dest root]
    rfl
  obtain ⟨trace, replay⟩ := invocation_replay call.bits call.stride call.cpu call.pc call.image call.executable
    call.bitsFit call.stride_fits call.multiple call.extent_fits call.sizeArg call.lengthArg call.grants
  have access := replay.borrowed_accesses call.rights
  have childRights : ∀ e ∈ trace, ∀ a ∈ e, CallAccess (reverseScope base s) (memoryEvent a) := by
    have translation := congrArg (Crypto.KzgBitReversal.RISCV64.scope (reversalBase base)) arr
    exact fun e he a ha => Eq.mp (congrArg (fun q => CallAccess q (memoryEvent a)) translation) (access e he a ha)
  have owns : ∀ j < byteLength Crypto.KzgBitReversal.riscvInstructions + 2,
      (reverseScope base s).protected (reversalBase base + BitVec.ofNat 64 j) := by
    intro j fit
    exact .inl (caller_region_contains_offset _ call.codeValid j (by
      rw [Crypto.KzgBitReversal.RISCV64.image_bytes] at fit
      exact fit))
  let child := narrow env.schedule (reverse_protected base s)
  obtain ⟨out, stepped, agree⟩ := replay.scheduled child (before.length + roots.length + secondEvents.length)
    (second.view_agrees first root) (fun e he a ha => within_scope (childRights e he a ha))
    (fun j fit => owns j (by omega))
  have wrapperCode (j : Nat) (fit : j < byteLength Crypto.KzgBitReversal.riscvInstructions + 2) :=
    second.code_cell first root _ (caller_region_contains_offset _ c.reversalValid j fit)
  have image : Crypto.Poly1305.RISCV64.loaded Crypto.KzgBitReversal.riscvInstructions (reversalBase base) entry :=
    fun j fit => (congrArg UInt8.ofBitVec (read8_of_cell _ (wrapperCode j (by omega)))).trans (c.reversalBytes j fit)
  have placement : ChunkCodePlacement Crypto.KzgBitReversal.riscvInstructions (reversalBase base) entry.mem :=
    ⟨env.reversalPlacement.window, (canExec_cells_eq _ _ _ _ wrapperCode).trans env.reversalPlacement.executable,
      env.reversalPlacement.packed⟩
  obtain ⟨final, run, aligned, stable⟩ := reverse_schedule_sail stepped image placement owns
    (fun p h => env.ram p (reverse_protected base s p h)) childRights
    (env.board.of_system (first.stable.trans (root.stable.trans second.system))) second.alive
  have frame (p : Addr) (held : (scope base s).protected p) (outside : ¬(table s).Contains p) :
      out.mem.cells p = entry.mem.cells p :=
    reverse_frame (reverse_protected base s) stepped childRights p held outside
  have sameScope := congrArg (Crypto.KzgBitReversal.RISCV64.scope (reversalBase base)) arr
  have nativeAgreement : BorrowAgreement (Crypto.KzgBitReversal.RISCV64.scope (reversalBase base) call.array).protected
      serial out := sameScope.symm ▸ agree
  have nativeFrame (p : Addr) (held : (Crypto.KzgBitReversal.RISCV64.scope (reversalBase base) call.array).protected p)
      (outside : ¬call.array.Contains p) : out.mem.cells p = call.cpu.mem.cells p := by
    have childHeld : (reverseScope base s).protected p := Eq.mp (congrArg (fun q : BorrowScope => q.protected p) sameScope) held
    exact (frame p (reverse_protected base s p childHeld) (arr ▸ outside)).trans
      ((second.view_agrees first root).memory p childHeld).symm
  have result := scheduled_result call nativeAgreement nativeFrame
  refine ⟨trace, final, out, run, aligned, stable, result, childRights, frame, replay.observations_eq, ?_⟩
  exact replay.event_count.trans_le (invocation_bound call.bits call.stride)

end
end Crypto.Kzg.Domain.RISCV64
