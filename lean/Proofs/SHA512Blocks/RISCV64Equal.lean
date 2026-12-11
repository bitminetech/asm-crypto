import Proofs.SHA512Blocks.EthLibCompression
import Proofs.SHA512Blocks.MemoryWriteEncoding
import Proofs.SHA512Blocks.RISCV64Platform
import Proofs.HMACSHA256.BorrowedNative
import Proofs.SHA512Blocks.RISCV64Ambient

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
open Crypto.Reference.SHA512Blocks (readState writeState ethLibBlocks ethLibBlocks_agrees)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

structure Entry (base : Addr) where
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

structure Invocation (base : Addr) extends Entry base where
  machine : Machine
  board : ScalarBoard machine
  agreement : StateAgrees machine view

private def Entry.owned {base : Addr} (call : Entry base) :=
  scope (addresses call.view) call.args.count (frame call.view) (code call.view) (constants call.view) (link call.view)

private abbrev Invocation.owned {base : Addr} (call : Invocation base) := call.toEntry.owned

open Crypto.BlsFpSqrt.ARM64.Restricted
open Crypto.SHA512OneShot.RISCV64 (WordReadSpan)
open Crypto.Poly1305.RISCV64 (savedBase)

private theorem regionOffset (r : Region) (valid : r.Valid) (offset j : Nat)
    (fit : offset + j < r.bytes) :
    r.Contains (r.base + BitVec.ofNat 64 offset + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset r valid _ fit

private theorem oneByte (p : Addr) (P : Addr → Prop) (hit : P p) (j : Nat) (lt : j < 1) :
    P (p + BitVec.ofNat 64 j) := by
  have eq : j = 0 := by omega
  simpa [eq] using hit

private theorem borrowedMemory {base : Addr} (call : Entry base) :
    NativeMemory (view call.owned call.view) call.args.count.toNat := by
  let s := call.view
  let own := call.owned
  let m := call.native
  have codeHeld (j : Nat) (fit : j < 1540) : own.protected (s.pc + BitVec.ofNat 64 j) :=
    .inl (.inr (.inr (.inl (caller_region_contains_offset _ call.regions.codeValid j fit))))
  have frameHeld (j : Nat) (fit : j < 752) : own.exclusive (localBase s + BitVec.ofNat 64 j) :=
    .inr (caller_region_contains_offset _ call.regions.frameValid j fit)
  have hashHeld (i : Nat) (hi : i < 8) (j : Nat) (hj : j < 8) :
      own.exclusive (s.reg 10#5 + wordOffset i + BitVec.ofNat 64 j) :=
    .inl (regionOffset _ call.regions.hashValid _ _ (by change 8 * i + j < 64; omega))
  have tableHeld (i : Nat) (hi : i < 80) (j : Nat) (hj : j < 8) :
      own.protected (s.pc + 1544#64 + wordOffset i + BitVec.ofNat 64 j) :=
    .inl (.inr (.inr (.inr (.inl (regionOffset _ call.regions.constantsValid _ _
      (by change 8 * i + j < 640; omega))))))
  have dataHeld (j : Nat) (fit : j < 128 * call.args.count.toNat) :
      own.protected (s.reg 11#5 + BitVec.ofNat 64 j) :=
    .inl (.inl (caller_region_contains_offset _ call.regions.dataValid j fit))
  have countHeld (j : Nat) (fit : j < 8) : own.protected (s.reg 12#5 + BitVec.ofNat 64 j) :=
    .inl (.inr (.inl (caller_region_contains_offset _ call.regions.countValid j fit)))
  have saveHeld (j : Nat) (fit : j < 104) : own.exclusive (savedBase s + BitVec.ofNat 64 j) := by
    rw [← local_saved_base, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact frameHeld (640 + j) (by omega)
  exact ⟨⟨fun i hi => (congrArg UInt8.ofBitVec (restricted_read8 _ _ _)).trans (m.text.loaded i hi),
      m.text.ram, (restricted_exec codeHeld).trans m.text.exec, m.text.length⟩,
    m.even, m.frameRAM, m.frameAligned,
    fun j fit => (restricted_read (oneByte _ _ (.inr (frameHeld j fit)))).trans (m.frameRead j fit),
    fun j fit => (restricted_write (oneByte _ _ (frameHeld j (by omega)))).trans (m.scheduleWrite j fit),
    (restricted_write saveHeld).trans m.saveWrite,
    ⟨m.hash.ram, m.hash.aligned, fun i fit => (restricted_read (fun j hj => .inr (hashHeld i fit j hj))).trans
      (m.hash.read i fit)⟩,
    fun i fit => (restricted_write (hashHeld i fit)).trans (m.hashWrite i fit),
    ⟨m.table.ram, m.table.aligned, fun i fit => (restricted_read (tableHeld i fit)).trans (m.table.read i fit)⟩,
    m.sourceRAM, fun j fit => (restricted_read (oneByte _ _ (dataHeld j fit))).trans (m.sourceRead j fit),
    m.countRAM, m.countAligned, (restricted_read countHeld).trans m.countRead⟩

private noncomputable def borrowedEntry {base : Addr} (call : Invocation base) : Entry base where
  view := view call.owned call.view
  args := call.args
  pc := call.pc
  regions := call.regions
  encoded := by simpa only [Encoded, view, CPU.write, restricted_read8] using call.encoded
  native := borrowedMemory call.toEntry
  table i := (restricted_read64 _ _ _).trans (call.table i)
  fetchSuffix := by simpa only [view, CPU.write, Arm64.Memory.read16, restricted_read8]
    using call.fetchSuffix
  stackAlign := call.stackAlign
  stackAvailable := call.stackAvailable
  returnEven := call.returnEven

private theorem borrowedRights {base : Addr} (call : Invocation base) :
    ScopedPermissions call.owned (borrowedEntry call).view.mem :=
  restricted_scope _ _

private def Entry.target {base : Addr} (call : Entry base) :=
  ethLibBlocks (readState call.args.state) call.args.count.toNat call.args.data

private def Entry.output {base : Addr} (call : Entry base) := returned call.view call.args.count.toNat

private theorem Entry.operands {base : Addr} (call : Entry base) : Operands call.view call.args :=
  operands_fromEntry call.regions call.encoded call.table

structure Invocation.Env {base : Addr} (call : Invocation base) where
  schedule : MemorySchedule call.owned.protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess call.owned (event tick state)

structure Invocation.PubliclyAgrees {base : Addr} (a b : Invocation base) : Prop where
  flow : PublicFlow [0, 2, 10, 11, 12] a.view b.view
  returnAddress : a.view.reg 1#5 = b.view.reg 1#5
  count : a.args.count = b.args.count

structure Result {base : Addr} (call : Entry base) (out : CPU) : Prop where
  cursor : out.pc = call.view.reg 1#5
  stack : out.reg 2#5 = call.view.reg 2#5
  status : out.reg 10#5 = 0#64
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = call.view.reg (frameSlot i.val).register
  platform : ∀ r : Crypto.RISCV64.Reg, r = 3#5 ∨ r = 4#5 → out.reg r = call.view.reg r
  chaining : ∀ i : Fin 64,
    out.mem.read8 (call.view.reg 10#5 + BitVec.ofNat 64 i.val) = (writeState call.target)[i.val].toBitVec
  shared : ∀ p, call.owned.shared p → out.mem.cells p = call.view.mem.cells p

private theorem length {base : Addr} (call : Entry base) : (argumentBlocks call.args).length = call.args.count.toNat :=
  Crypto.Reference.SHA512Blocks.readBlocks_length _ _

set_option maxRecDepth 8192 in
private theorem paired {base : Addr} {a b : Invocation base} (same : a.PubliclyAgrees b) :
    ∃ events, BorrowedSailTrace a.owned.protected (borrowedEntry a).view events (borrowedEntry a).output ∧
      BorrowedSailTrace b.owned.protected (borrowedEntry b).view events (borrowedEntry b).output ∧
      events.length ≤ 16400 * a.args.count.toNat + 64 := by
  let x := borrowedEntry a
  let y := borrowedEntry b
  have sizes : (argumentBlocks x.args).length = (argumentBlocks y.args).length := by
    rw [length x, length y]
    exact congrArg BitVec.toNat same.count
  have m : NativeMemory x.view (argumentBlocks x.args).length := by rw [length x]; exact x.native
  have n : NativeMemory y.view (argumentBlocks y.args).length := by rw [length y]; exact y.native
  have counts : (counted x.view).reg 12#5 = (counted y.view).reg 12#5 := by
    rw [counted_value _ x.operands.countApart, counted_value _ y.operands.countApart,
      x.operands.count, y.operands.count]
    exact same.count
  have flow : PublicFlow [0, 2, 10, 11, 12] x.view y.view := ⟨same.flow.1, same.flow.2⟩
  obtain ⟨es, one, two, cost⟩ := returned_sailTracePublic (argumentBlocks x.args) (argumentBlocks y.args)
    sizes (native_fromMemory m x.operands (borrowedRights a)) (native_fromMemory n y.operands (borrowedRights b))
    (admitted_inputs x.operands) (admitted_inputs y.operands) (borrowedRights a) (borrowedRights b) flow counts
  rw [length x] at one cost
  rw [length y] at two
  exact ⟨es, one, two, cost⟩

private def scheduled {base : Addr} (call : Invocation base) (env : call.Env)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ next, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env.schedule 0
    call.machine call.view events next out ∧ StateAgrees next out ∧ SystemRegistersAgree call.machine next

set_option maxRecDepth 8192 in
private theorem result_serial {base : Addr} (call : Entry base)
    (rights : ScopedPermissions call.owned call.view.mem)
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
  · apply state_writeBytes _ _ call.target
    intro i
    simpa only [Entry.target, ethLibBlocks_agrees] using (returned_reference operands i).2
  · intro p borrowed
    apply path.keepsUnwritable
    cases write : ((call.view.mem.perm p).w && !(call.view.mem.perm p).x)
    · rfl
    · exact False.elim (call.regions.immutable p borrowed (rights.write p write))

private theorem liftNative {base : Addr} (call : Invocation base) (env : call.Env) {events}
    (path : BorrowedSailTrace call.owned.protected (borrowedEntry call).view events (borrowedEntry call).output) :
    ∃ out, scheduled call env events out ∧ Result call.toEntry out := by
  let serial :=  borrowedEntry call
  have reference := result_serial serial (borrowedRights call) path
  obtain ⟨next, out, run, state, equal, system, shared⟩ :=
    path.scheduleAmbient env.schedule 0 call.view (BorrowAgreement.refl _ _) call.machine call.board call.agreement
  have regs : serial.output.regs = out.regs := equal.registers
  have reg (r : Crypto.RISCV64.Reg) : out.reg r = serial.output.reg r := by unfold CPU.reg; rw [regs]
  refine ⟨out, ⟨next, run, state, system⟩, ⟨equal.pc.symm.trans reference.cursor, (reg _).trans reference.stack,
    (reg _).trans reference.status, fun i => (reg _).trans (reference.saved i),
    fun r h => (reg _).trans (reference.platform r h), ?_, ?_⟩⟩
  · intro i
    have inside : (addresses call.view).hashRegion.Contains (call.view.reg 10#5 + BitVec.ofNat 64 i.val) :=
      caller_region_contains_offset _ call.regions.hashValid i.val i.isLt
    rw [← restricted_read8 call.owned out.mem]
    exact (read8_of_cell _ (equal.memory _ (.inr (.inl inside))).symm).trans (reference.chaining i)
  · intro p held
    exact shared p held (call.regions.immutable p held)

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
  result call := Result call.toEntry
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
  exact trace.accesses (borrowedRights call) event found native inside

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
