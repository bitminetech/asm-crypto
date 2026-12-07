import Proofs.SHA512Blocks.MemoryWriteEncoding
import Proofs.SHA512Blocks.RISCV64Platform
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.SHA512Blocks.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace NativeOp nativeInstruction)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.Reference.SHA512Block (roundConstant)
open Crypto.Reference.SHA512Blocks (readState writeState sha512Blocks)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

structure Invocation (base : Addr) where
  view : CPU
  args : Arguments
  pc : view.pc = base
  regions : EntryMemory (addresses view) args.count (frame view) (code view) (constants view) (link view)
  encoded : Encoded view.mem.read8 (addresses view) args
  native : NativeMemory view args.count.toNat
  table : ∀ i : Fin 80, view.mem.read64 ((constants view).base + wordOffset i.val) = roundConstant i
  fetchSuffix : view.mem.read16 (view.pc + 1538#64) = 1#16
  stackAlign : (view.reg 2#5).toNat % 16 = 0
  stackAvailable : 752 ≤ (view.reg 2#5).toNat
  returnEven : (view.reg 1#5).toNat % 2 = 0
  machine : Machine
  board : ScalarBoard machine
  agreement : StateAgrees machine view
  rights : ScopedPermissions (scope (addresses view) args.count (frame view) (code view) (constants view) (link view)) view.mem

private def Invocation.owned {base : Addr} (call : Invocation base) :=
  scope (addresses call.view) call.args.count (frame call.view) (code call.view) (constants call.view) (link call.view)

private def Invocation.target {base : Addr} (call : Invocation base) :=
  (sha512Blocks (readState call.args.state) call.args.data.toArray call.args.count.toNat).2

private def Invocation.output {base : Addr} (call : Invocation base) := returned call.view call.args.count.toNat

private theorem Invocation.operands {base : Addr} (call : Invocation base) : Operands call.view call.args :=
  operands_fromEntry call.regions call.encoded call.table

structure Invocation.Env {base : Addr} (call : Invocation base) where
  schedule : MemorySchedule call.owned.protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess call.owned (event tick state)

structure Invocation.PubliclyAgrees {base : Addr} (a b : Invocation base) : Prop where
  flow : PublicFlow [0, 2, 10, 11, 12] a.view b.view
  returnAddress : a.view.reg 1#5 = b.view.reg 1#5
  count : a.args.count = b.args.count

structure Result {base : Addr} (call : Invocation base) (out : CPU) : Prop where
  cursor : out.pc = call.view.reg 1#5
  stack : out.reg 2#5 = call.view.reg 2#5
  status : out.reg 10#5 = 0#64
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = call.view.reg (frameSlot i.val).register
  platform : ∀ r : Crypto.RISCV64.Reg, r = 3#5 ∨ r = 4#5 → out.reg r = call.view.reg r
  chaining : ∀ i : Fin 64,
    out.mem.read8 (call.view.reg 10#5 + BitVec.ofNat 64 i.val) = (writeState call.target)[i.val].toBitVec
  shared : ∀ p, call.owned.shared p → out.mem.cells p = call.view.mem.cells p

private theorem length {base : Addr} (call : Invocation base) : (argumentBlocks call.args).length = call.args.count.toNat :=
  Crypto.Reference.SHA512Blocks.readBlocks_length _ _

set_option maxRecDepth 8192 in
private theorem paired {base : Addr} {a b : Invocation base} (same : a.PubliclyAgrees b) :
    ∃ events, BorrowedSailTrace a.owned.protected a.view events a.output ∧
      BorrowedSailTrace b.owned.protected b.view events b.output ∧
      events.length ≤ 16400 * a.args.count.toNat + 64 := by
  have sizes : (argumentBlocks a.args).length = (argumentBlocks b.args).length := by
    rw [length a, length b, same.count]
  have m : NativeMemory a.view (argumentBlocks a.args).length := by rw [length a]; exact a.native
  have n : NativeMemory b.view (argumentBlocks b.args).length := by rw [length b]; exact b.native
  have counts : (counted a.view).reg 12#5 = (counted b.view).reg 12#5 := by
    rw [counted_value _ a.operands.countApart, counted_value _ b.operands.countApart,
      a.operands.count, b.operands.count, same.count]
  obtain ⟨es, one, two, cost⟩ := returned_sailTracePublic (argumentBlocks a.args) (argumentBlocks b.args)
    sizes (native_fromMemory m a.operands a.rights) (native_fromMemory n b.operands b.rights)
    (admitted_inputs a.operands) (admitted_inputs b.operands) a.rights b.rights same.flow counts
  rw [length a] at one cost
  rw [length b] at two
  exact ⟨es, one, two, cost⟩

private def scheduled {base : Addr} (call : Invocation base) (env : call.Env)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ next, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env.schedule 0
    call.machine call.view events next out ∧ StateAgrees next out ∧ SystemRegistersAgree call.machine next

set_option maxRecDepth 8192 in
private theorem result_serial {base : Addr} (call : Invocation base)
    {events} (path : BorrowedSailTrace call.owned.protected call.view events call.output) :
    Result call call.output := by
  let blocks := argumentBlocks call.args
  have fit : blocks.length < 2 ^ 64 := (length call).symm ▸ call.args.count.isLt
  have operands := call.operands
  have input := admitted_inputs operands
  have count := admitted_count operands
  have done : call.output = returned call.view blocks.length := congrArg (returned call.view) (length call).symm
  refine ⟨?_, ?_, returned_status _ _, ?_, returned_platformRegisters _ _, ?_, ?_⟩
  · rw [done]
    exact runCompressor_returns _ blocks fit input count operands.hashApart call.returnEven
  · rw [done]
    exact runCompressor_stack _ blocks fit input count
  · intro i
    rw [done]
    exact runCompressor_saved _ blocks fit input count operands.hashApart i
  · exact state_writeBytes _ _ call.target (fun i => (returned_reference operands i).2)
  · intro p borrowed
    apply path.keepsUnwritable
    cases write : ((call.view.mem.perm p).w && !(call.view.mem.perm p).x)
    · rfl
    · exact False.elim (call.regions.immutable p borrowed (call.rights.write p write))

private theorem liftNative {base : Addr} (call : Invocation base) (env : call.Env) {events}
    (path : BorrowedSailTrace call.owned.protected call.view events call.output) :
    ∃ out, scheduled call env events out ∧ Result call out := by
  have reference := result_serial call path
  obtain ⟨next, out, run, state, equal, system⟩ :=
    path.schedule env.schedule 0 call.view (BorrowAgreement.refl _ _) call.machine call.board call.agreement
  have reg (r : Crypto.RISCV64.Reg) : out.reg r = call.output.reg r := by unfold CPU.reg; rw [equal.registers]
  refine ⟨out, ⟨next, run, state, system⟩, ⟨equal.pc.symm.trans reference.cursor, (reg _).trans reference.stack,
    (reg _).trans reference.status, fun i => (reg _).trans (reference.saved i),
    fun r h => (reg r).trans (reference.platform r h), ?_, ?_⟩⟩
  · intro i
    have inside : (addresses call.view).hashRegion.Contains (call.view.reg 10#5 + BitVec.ofNat 64 i.val) :=
      caller_region_contains_offset _ call.regions.hashValid i.val i.isLt
    exact (read8_of_cell _ (equal.memory _ (.inr (.inl inside))).symm).trans (reference.chaining i)
  · intro p shared
    exact (equal.memory p (.inl shared)).symm.trans (reference.shared p shared)

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Env
  Profile := fun _ => Unit
  scope := Invocation.owned
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := Result
  stepBound call := 16400 * call.args.count.toNat + 64
  scheduled := scheduled
  costed call env _ events out cost := scheduled call env events out ∧ cost = events.length
  samePublic := Invocation.PubliclyAgrees

private theorem complete : specification.Complete := by
  intro base call env
  have reflexive : call.PubliclyAgrees call := ⟨⟨rfl, fun _ _ => rfl⟩, rfl, rfl⟩
  obtain ⟨events, trace, _, cost⟩ := paired reflexive
  obtain ⟨out, run, result⟩ := liftNative call env trace
  refine ⟨out, events, run, cost, result, ?_⟩
  intro event found access member
  obtain ⟨native, inside, rfl⟩ := List.mem_map.mp (show access ∈ event.map memoryEvent from member)
  exact trace.accesses call.rights event found native inside

private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨events, left, right, _⟩ := paired same
  obtain ⟨outA, runA, _⟩ := liftNative a envA left
  obtain ⟨outB, runB, _⟩ := liftNative b envB right
  exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

namespace sha512Blocks

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun h => h.1)

end sha512Blocks

end Crypto.SHA512Blocks.RISCV64

namespace Crypto.SHA512Blocks.RISCV64.sha512_blocks

abbrev requirements := sha512Blocks.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements := sha512Blocks.equal

end Crypto.SHA512Blocks.RISCV64.sha512_blocks
