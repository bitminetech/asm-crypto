import Proofs.SHA512Final.X86Paired
import Proofs.SHA512Final.X86ResultState
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.SHA512Final.X86_64

open X86 Crypto.Baseline
open Crypto.Reference.SHA512Final (Input digestState)
open Crypto.X86_64 (Event Environment ReportedAccess platformState savedReg byteView byteView_read)
open Crypto.Reference.SHA512Digest (lastPadBlock)
open Crypto.SHA512OneShot (blockFromBytes)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority PermittedAccesses)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def scope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (blockImage base).Contains p ∨ (returnSlot s).Contains p
  exclusive p := (context s).Contains p ∨ (digest s).Contains p ∨ (stack s).Contains p

def granted (base : Val) (s : Cpu) : Authority where
  readable p := (scope base s).protected p
  writable p := (scope base s).exclusive p
  executable p := (blockImage base).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  input : Input
  entry : ReturnEntry base (granted base cpu) cpu input
  tail : TailLoaded cpu input
  chain : ChainLoaded cpu input
  authority : Authority
  readBorrow : ∀ p, (scope base cpu).protected p → authority.readable p
  writeBorrow : ∀ p, (scope base cpu).exclusive p → authority.writable p
  execBorrow : ∀ p, (blockImage base).Contains p → authority.executable p
  returnFrame : (returnSlot cpu).Disjoint (stack cpu)

def Invocation.env {base : Val} (call : Invocation base) :=
  Environment (scope base call.cpu)

theorem scoped_grants (base : Val) (s : Cpu) : ScopedAuthority (scope base s) (granted base s) :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => .inl (.inl h)⟩

private theorem image_byte {base : Val}
    (valid : (blockImage base).Valid) (r : Routine) (i : Nat) (within : i < r.width) :
    (blockImage base).Contains (r.address base + BitVec.ofNat 64 i) := by
  have bound : ∀ r : Routine, r.offset + r.width ≤ 2064 := by
    intro r
    cases r <;> decide +kernel
  change (blockImage base).Contains (base + BitVec.ofNat 64 r.offset + BitVec.ofNat 64 i)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by have := bound r; change r.offset + i < 2064; omega)

theorem blocksAuthority {base : Val} (call : Invocation base) :
    BlocksAuthority base (granted base call.cpu) call.cpu where
  imageRead := fun _ h => .inl (.inl h)
  blocksExec := by
    intro p inside
    exact Crypto.HMACSHA256.regionSlice_inside (blockImage base) 288 1135 call.entry.imageValid
      (by change 288 + 1135 ≤ 2064; decide) p inside

theorem shared_readOnly {base : Val} (call : Invocation base) (p : Val)
    (owned : (scope base call.cpu).shared p) : ¬(granted base call.cpu).writable p := by
  intro write
  rcases owned with image | link <;> rcases write with ctx | out | frame
  · exact call.entry.stateImage p ⟨ctx, image⟩
  · exact call.entry.digestImage p ⟨out, image⟩
  · exact call.entry.frameImage p ⟨frame, image⟩
  · exact call.entry.returnContext p ⟨link, ctx⟩
  · exact call.entry.returnDigest p ⟨link, out⟩
  · exact call.returnFrame p ⟨link, frame⟩

structure ABI (s out : Cpu) : Prop where
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  returnPC : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  status : out.regs.get .rax = 0#64
  live : out.ms = none
  platform : platformState out = platformState s

structure Result {base : Val} (call : Invocation base) (out : Cpu) : Prop where
  digest : ∀ i : Fin 64, out.mem.read (call.cpu.regs.get .rsi + BitVec.ofNat 64 i.val) =
    (digestState call.input).bytes[i.val].toBitVec
  chain : ∀ i : Fin 8, out.mem.readSize .q (address call.cpu i) = (digestState call.input).words.get i
  count : out.mem.readSize .q (call.cpu.regs.get .rdi + 64#64) = call.input.count
  finalBuffer : blockFromBytes (byteView out.mem) (call.cpu.regs.get .rdi + 72#64) =
    lastPadBlock (paddingWitness call.input)
  abi : ABI call.cpu out
  shared : ∀ p, (scope base call.cpu).shared p → out.mem.read p = call.cpu.mem.read p

set_option maxRecDepth 16384 in
theorem serial_result {base : Val} (call : Invocation base) {events}
    (path : LinkedReplay base (granted base call.cpu) call.cpu events (done call.cpu call.input)) :
    Result call (done call.cpu call.input) :=
  let native := restore_final call.entry
  ⟨final_bytes call.entry call.chain call.tail, final_chain call.entry call.chain call.tail,
    final_count call.entry, final_buffer call.entry call.tail,
    ⟨native.stack, native.pc, native.saved, native.status, native.live, path.platform⟩,
    fun p held => path.keepsReadOnly p (shared_readOnly call p held)⟩

private theorem ambientGrants {base : Val} (call : Invocation base) {s : Cpu} {op : Instr} {data}
    (grants : PermittedAccesses (granted base call.cpu) s op data) :
    PermittedAccesses call.authority s op data := by
  refine ⟨fun p hit => ⟨(grants.1 p hit).1, call.execBorrow p (grants.1 p hit).2⟩, ?_⟩
  intro a member p hit
  have access := grants.2 a member p hit
  refine ⟨access.1, ?_⟩
  cases writing : a.write
  · exact call.readBorrow p (by simpa [writing] using access.2)
  · exact call.writeBorrow p (by simpa [writing] using access.2)

private theorem ambientSchedule {base : Val} (call : Invocation base) {s out : Cpu}
    {env : call.env} {tick : Nat} {events}
    (run : LinkedSchedule base (granted base call.cpu) env tick s events out) :
    LinkedSchedule base call.authority env tick s events out := by
  induction run with
  | nil => exact .nil _ _
  | step routine fetched form grants safe _ ih =>
    exact .step routine fetched form (ambientGrants call grants) safe ih

set_option maxRecDepth 16384 in
theorem lift_result {base : Val} (call : Invocation base) (env : call.env) {serial : Cpu}
    {events} (path : LinkedReplay base (granted base call.cpu) call.cpu events serial)
    (result : Result call serial) :
    ∃ out, LinkedSchedule base call.authority env 0 call.cpu events out ∧ Result call out := by
  obtain ⟨memory, run, cells⟩ := path.scheduled (scoped_grants base call.cpu)
    (fun r i h => .inl (.inl (image_byte call.entry.imageValid r i h))) env 0 call.cpu.mem
    (fun _ _ => rfl)
  refine ⟨_, ambientSchedule call run, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    let p := call.cpu.regs.get .rsi + BitVec.ofNat 64 i.val
    have within : (digest call.cpu).Contains p :=
      caller_region_contains_offset _ call.entry.digestValid _ i.isLt
    exact (cells p (.inr (.inr (.inl within)))).trans (result.digest i)
  · intro i
    refine Eq.trans ?_ (result.chain i)
    apply Mem.readN_congr _ _ _ 8
    intro j fit
    exact cells _ (.inr (.inl (chain_byte_context call.entry.toEntry i ⟨j, fit⟩)))
  · refine Eq.trans ?_ result.count
    apply Mem.readN_congr _ _ _ 8
    intro j fit
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add]
    exact cells _ (.inr (.inl (caller_region_contains_offset _ call.entry.contextValid _
      (by change 64 + j < 200; omega))))
  · refine Eq.trans ?_ result.finalBuffer
    apply blockFromBytes_congr
    intro j fit
    simp only [byteView_read, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact cells _ (.inr (.inl (caller_region_contains_offset _ call.entry.contextValid (72 + j)
      (by change 72 + j < 200; omega))))
  · exact ⟨result.abi.stack, result.abi.returnPC, result.abi.saved, result.abi.status, result.abi.live, result.abi.platform⟩
  · intro p held
    exact (cells p (.inl held)).trans (result.shared p held)

theorem serial_frame {base : Val} (call : Invocation base) {events out}
    (run : LinkedReplay base (granted base call.cpu) call.cpu events out)
    (p : Val) (outside : ¬(scope base call.cpu).exclusive p) :
    out.mem.read p = call.cpu.mem.read p :=
  run.keepsReadOnly p outside


def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.env
  Profile := fun _ => Unit
  scope := fun {base} call => scope base call.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => 22500
  scheduled := fun {base} call env events out => LinkedSchedule base call.authority env 0 call.cpu events out
  costed := fun {base} call env _ events out cost =>
    LinkedSchedule base call.authority env 0 call.cpu events out ∧ cost = events.length
  samePublic := fun a b => PublicEntry a.cpu b.cpu a.input b.input

set_option maxRecDepth 8192 in
private theorem complete : specification.Complete := by
  intro base call env
  obtain ⟨events, trace, _, count⟩ := paired call.entry call.entry (blocksAuthority call) (blocksAuthority call)
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨out, run, result⟩ := lift_result call env trace (serial_result call trace)
  exact ⟨out, events, run, count, result, fun e found access member =>
    (List.mem_singleton.mp member).symm ▸ trace.borrowed (scoped_grants base call.cpu) e found⟩

set_option maxRecDepth 8192 in
private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨events, traceA, traceB, _⟩ := paired a.entry b.entry (blocksAuthority a) (blocksAuthority b) same
  obtain ⟨outA, runA, _⟩ := lift_result a envA traceA (serial_result a traceA)
  obtain ⟨outB, runB, _⟩ := lift_result b envB traceB (serial_result b traceB)
  exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

namespace sha512_final

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun h => h.1)

end sha512_final

end Crypto.SHA512Final.X86_64
