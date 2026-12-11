import Proofs.SHA512Blocks.EthLibCompression
import Proofs.SHA512Blocks.X86Placement
import Proofs.SHA512Blocks.MemoryWriteEncoding
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.SHA512Blocks.X86_64

open X86 Crypto.Baseline
open Crypto.Reference.SHA512Blocks (readState writeState ethLibBlocks ethLibBlocks_agrees)
open Crypto.X86_64 (Event Environment ReportedAccess platformState savedReg byteView_read64 byteView_read)
open Crypto.X86_64.FieldReplay (ScheduledExecution)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority PermittedAccesses)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.SHA512Block.X86_64 (blockImage decodeChunk BlockReplay CompressionPublicMatch hashAddress inputHash)

structure Invocation (base : Val) where
  view : Cpu
  args : Arguments
  pc : view.rip = base
  native : NativeMemory view args
  authority : Authority
  readBorrow : ∀ p, (X86_64.owned view args).protected p → authority.readable p
  writeBorrow : ∀ p, (X86_64.owned view args).exclusive p → authority.writable p
  execBorrow : ∀ p, (code view).Contains p → authority.executable p

private def Invocation.owned {base : Val} (call : Invocation base) := X86_64.owned call.view call.args

private def Invocation.granted {base : Val} (call : Invocation base) := X86_64.authority call.view call.args

private def Invocation.target {base : Val} (call : Invocation base) :=
  ethLibBlocks (readState call.args.state) call.args.count.toNat call.args.data

private def Invocation.output {base : Val} (call : Invocation base) :=
  returned call.args.count.toNat call.view

private theorem Invocation.scoped {base : Val} (call : Invocation base) : ScopedAuthority call.owned call.granted :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => .inl (.inr (.inr (.inl h)))⟩

private theorem Invocation.protectedImage {base : Val} (call : Invocation base) :
    ∀ i < Crypto.Keccak256.byteLength blockImage, call.owned.protected (base + BitVec.ofNat 64 i) := by
  intro j fit
  have width : Crypto.Keccak256.byteLength blockImage = 1135 := by decide +kernel
  have h := caller_region_contains_offset _ call.native.entry.geometry.codeValid j (by rwa [width] at fit)
  have own : call.owned.protected (call.view.rip + BitVec.ofNat 64 j) := .inl (.inr (.inr (.inl h)))
  exact (congrArg (fun a : Val => a + BitVec.ofNat 64 j) call.pc) ▸ own

structure Invocation.Public {base : Val} (a b : Invocation base) : Prop where
  stack : a.view.regs.get .rsp = b.view.regs.get .rsp
  source : a.view.regs.get .rsi = b.view.regs.get .rsi
  hash : hashAddress a.view = hashAddress b.view
  countAddress : a.view.regs.get .rdx = b.view.regs.get .rdx
  count : a.args.count = b.args.count
  returnPC : a.view.mem.readSize .q (a.view.regs.get .rsp) = b.view.mem.readSize .q (b.view.regs.get .rsp)

private theorem Invocation.countedValue {base : Val} (call : Invocation base) :
    (counted call.view).regs.get .rdx = BitVec.ofNat 64 (argumentBlocks call.args).length := by
  have ready := entryCompression call.native.entry
  rw [counted_view _ ready.live ready.countAway]
  change ((_ : Regs).set .rdx _).get .rdx = _
  rw [Regs.get_set_same]
  exact ready.value

set_option maxRecDepth 8192 in
private theorem paired {base : Val} {a b : Invocation base} (same : Invocation.Public a b) :
    ∃ codeList events,
      BlockReplay base a.granted a.view codeList events a.output ∧
      BlockReplay base b.granted b.view codeList events b.output ∧ events.length ≤ 10008 * a.args.count.toNat + 32 := by
  have size : (argumentBlocks a.args).length = (argumentBlocks b.args).length := by
    rw [length_args, length_args, same.count]
  have ap : CompressorPlacement base a.granted (argumentBlocks a.args).length a.view :=
    cast (congrArg (fun addr => CompressorPlacement addr a.granted (argumentBlocks a.args).length a.view) a.pc)
      (nativePlacement a.native)
  have bp : CompressorPlacement base b.granted (argumentBlocks b.args).length b.view :=
    cast (congrArg (fun addr => CompressorPlacement addr b.granted (argumentBlocks b.args).length b.view) b.pc)
      (nativePlacement b.native)
  have left := inputFromEntry a.native.entry
  have right := inputFromEntry b.native.entry
  have publicly : CompressionPublicMatch a.view b.view :=
    ⟨⟨a.pc.trans b.pc.symm, same.stack, same.source⟩, same.hash⟩
  obtain ⟨ops, events, x, y, cost⟩ := runCompressor_tracePublic _ _ size ap bp left.ready right.ready publicly
    left.live right.live same.countAddress a.countedValue b.countedValue
    (fun _ => canonicalOff a.native.entry 1115 (by decide))
    (fun _ => canonicalOff b.native.entry 1115 (by decide))
  rw [length_args] at x y cost
  exact ⟨ops, events, x, y, cost⟩

structure Result {base : Val} (call : Invocation base) (out : Cpu) : Prop where
  stack : out.regs.get .rsp = call.view.regs.get .rsp + 8#64
  cursor : out.rip = call.view.mem.readSize .q (call.view.regs.get .rsp)
  status : out.regs.get .rax = 0#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = call.view.regs.get (savedReg i)
  platform : platformState out = platformState call.view
  chaining : ∀ i : Fin 64,
    out.mem.read (hashAddress call.view + BitVec.ofNat 64 i.val) = (writeState call.target)[i.val].toBitVec
  shared : ∀ p, call.owned.shared p → out.mem.read p = call.view.mem.read p

private theorem initialHash {base : Val} (call : Invocation base) : inputHash call.view = readState call.args.state := by
  apply Crypto.Reference.SHA512Digest.stateWords_injective
  apply Vector.ext
  intro k fit
  let i : Fin 8 := ⟨k, fit⟩
  change (inputHash call.view).words.get i = (readState call.args.state).words.get i
  have byte (j : Fin 64) :
      (Crypto.X86_64.byteView call.view.mem).read8 (hashAddress call.view + BitVec.ofNat 64 j.val) =
        call.args.state[j].toBitVec := by
    rw [byteView_read]
    exact call.native.entry.initial.1 j
  rw [state_read64 _ _ _ byte, ← byteView_read64]
  rcases i with ⟨i, h⟩
  interval_cases i <;> rfl

private theorem replayPlatform {base : Val} {auth : Authority} {s t : Cpu} {ops events}
    (trace : BlockReplay base auth s ops events t) : platformState t = platformState s := by
  induction trace with
  | nil => rfl
  | step live _ form _ _ _ ih => exact ih.trans (form.platform _ live)

set_option maxRecDepth 8192 in
private theorem serialResult {base : Val} (call : Invocation base) {ops events}
    (trace : BlockReplay base call.granted call.view ops events call.output) : Result call call.output := by
  let blocks := argumentBlocks call.args
  have result : CompressorResult call.view call.output blocks := by
    have fact := runCompressor_result call.view blocks (inputFromEntry call.native.entry)
    rw [show blocks.length = _ from length_args call.args] at fact
    exact fact
  refine ⟨result.stack, result.cursor, result.status, result.live, result.saved, replayPlatform trace, ?_, ?_⟩
  · intro i
    rw [← byteView_read]
    apply state_writeBytes _ _ call.target _ i
    intro j
    rw [← byteView_read64, result.digest j, initialHash call, Invocation.target, ethLibBlocks_agrees]
    rfl
  · intro p borrowed
    have entry := call.native.entry.geometry
    have never := entry.immutable p borrowed
    apply result.outside
    · exact caller_outside_delta _ entry.frameValid p (fun h => never (.inr h))
    · exact caller_outside_delta _ entry.hashValid p (fun h => never (.inl h))

private theorem ambientGrants {base : Val} (call : Invocation base) {s : Cpu} {op : Instr} {data}
    (grants : PermittedAccesses call.granted s op data) : PermittedAccesses call.authority s op data := by
  refine ⟨fun p hit => ⟨(grants.1 p hit).1, call.execBorrow p (grants.1 p hit).2⟩, ?_⟩
  intro a member p hit
  have access := grants.2 a member p hit
  refine ⟨access.1, ?_⟩
  cases writing : a.write
  · exact call.readBorrow p (by simpa [writing] using access.2)
  · exact call.writeBorrow p (by simpa [writing] using access.2)

private theorem ambientSchedule {base : Val} (call : Invocation base) {s out : Cpu}
    {env : Environment call.owned} {tick : Nat} {events}
    (view : ScheduledExecution decodeChunk blockImage base call.granted env tick s events out) :
    ScheduledExecution decodeChunk blockImage base call.authority env tick s events out := by
  induction view with
  | nil => exact .nil _ _
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (ambientGrants call grants) ih

private def scheduled {base : Val} (call : Invocation base) (env : Environment call.owned)
    (events : List Event) (out : Cpu) :=
  ScheduledExecution decodeChunk blockImage base call.authority env 0 call.view events out

private theorem liftNative {base : Val} (call : Invocation base) (env : Environment call.owned) {ops events}
    (trace : BlockReplay base call.granted call.view ops events call.output) :
    ∃ out, scheduled call env events out ∧ Result call out := by
  have result := serialResult call trace
  obtain ⟨memory, ran, cells⟩ := trace.scheduled env call.scoped call.protectedImage 0 call.view.mem (fun _ _ => rfl)
  refine ⟨_, ambientSchedule call ran, ⟨result.stack, result.cursor, result.status, result.live, result.saved, result.platform, ?_, ?_⟩⟩
  · intro i
    have inside := caller_region_contains_offset _ call.native.entry.geometry.hashValid i.val i.isLt
    exact (cells _ (.inr (.inl inside))).trans (result.chaining i)
  · intro p shared
    exact (cells p (.inl shared)).trans (result.shared p shared)

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment call := Environment call.owned
  Profile := fun _ => Unit
  scope := Invocation.owned
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound call := 10008 * call.args.count.toNat + 32
  scheduled := scheduled
  costed call env _ events out cost := scheduled call env events out ∧ cost = events.length
  samePublic := Invocation.Public

private theorem complete : specification.Complete := by
  intro base call env
  have same : Invocation.Public call call := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, events, trace, _, cost⟩ := paired same
  obtain ⟨out, ran, result⟩ := liftNative call env trace
  refine ⟨out, events, ran, cost, result, ?_⟩
  intro event present access member
  have fact : access = ReportedAccess event.1 event.2.1 event.2.2 := List.mem_singleton.mp member
  subst access
  exact trace.borrowed_accesses call.scoped event present

private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨_, events, first, second, _⟩ := paired same
  obtain ⟨outA, x, _⟩ := liftNative a envA first
  obtain ⟨outB, y, _⟩ := liftNative b envB second
  exact ⟨outA, outB, events, events.length, ⟨x, rfl⟩, ⟨y, rfl⟩⟩

namespace sha512Blocks

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun h => h.1)

end sha512Blocks
end Crypto.SHA512Blocks.X86_64

namespace Crypto.SHA512Blocks.X86_64.sha512_blocks

abbrev requirements := sha512Blocks.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements := sha512Blocks.equal

end Crypto.SHA512Blocks.X86_64.sha512_blocks
