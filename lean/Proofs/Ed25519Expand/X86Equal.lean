import Proofs.Ed25519Expand.X86Finish
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.Expand.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (BorrowedNative regionSlice regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.Keccak256 (byteLength)
open Crypto.Reference.Ed25519ExpandRFC (reference)
open Crypto.SHA512Blocks.X86_64.Caller (ABI AuthorityFlows CallerEntry Routine caller_granted callMemory
  logicalAuthority seedDescriptor)
open Crypto.X86_64 (Environment Event ReportedAccess)

structure Invocation.PubliclyAgrees {base : Val} {windows : LinkProfile} (a b : Invocation base windows) : Prop where
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  seedPointer : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi
  outputPointer : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi
  returnPC : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

structure NativeResult {base : Val} {windows : LinkProfile} (c : Invocation base windows) (out : Cpu) : Prop where
  abi : ABI c.cpu out
  scalar : ∀ i : Fin 32, out.mem.read (c.cpu.regs.get .rsi + BitVec.ofNat 64 i.val) =
    (reference c.seed).1[i.val].toBitVec
  noncePrefix : ∀ i : Fin 32, out.mem.read (c.cpu.regs.get .rsi + BitVec.ofNat 64 (32 + i.val)) =
    (reference c.seed).2[i.val].toBitVec
  shared : ∀ p, c.scope.shared p → out.mem.read p = c.cpu.mem.read p

def specification (windows : LinkProfile) : BorrowedNative where
  State := Cpu
  Event := Event
  Call := fun base => Invocation base windows
  Environment := fun c => Environment c.scope
  Profile := fun _ => Unit
  scope := Invocation.scope
  accesses event := [ReportedAccess event.1 event.2.1 event.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := NativeResult
  stepBound _ := 25033
  scheduled := fun {base} c env events out => Schedule windows base c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    Schedule windows base c.authority env 0 c.cpu events out ∧ cost = events.length ∧ cost ≤ 25033
  samePublic := Invocation.PubliclyAgrees

private theorem Invocation.savedAway {base : Val} {windows : LinkProfile} (c : Invocation base windows) (i : Fin 48) :
    ¬ (logicalAuthority c.shaBase c.shaEntry (seedDescriptor c.seed) 56).writable
      (savedBase c.cpu + BitVec.ofNat 64 i.val) := by
  have slice := c.savedInFrame i.val i.isLt
  have within := c.frameSlice 1112 48 (by decide) slice
  intro writes
  change (callMemory c.shaBase c.shaEntry 56).scope.exclusive _ at writes
  rcases writes with out | frame
  · exact c.outputFrame _ ⟨c.shaMemory.2.1 ▸ out, within⟩
  · have apart := regionSlices_disjoint (frameRegion c.cpu) 0 1032 1112 48 c.frameValid
      (by decide) (by change 1112 + 48 ≤ 1160; decide)
    exact apart _ ⟨c.shaMemory.2.2.1 ▸ frame, slice⟩

private theorem foldResult {base : Val} {windows : LinkProfile} {c : Invocation base windows} {hashOut : Cpu} {events}
    (path : Replay windows base c.granted c.cpu events (finished hashOut)) (tail : Finish c hashOut) :
    NativeResult c (finished hashOut) :=
  ⟨⟨tail.stack, tail.returnPC, tail.saved, tail.status, tail.live, path.platform⟩,
    tail.scalar, tail.noncePrefix, path.keepsShared c⟩

set_option maxRecDepth 8192 in
theorem paired {base : Val} {windows : LinkProfile} {a b : Invocation base windows} (same : a.PubliclyAgrees b) :
    ∃ events outA outB, Replay windows base a.granted a.cpu events outA ∧
      Replay windows base b.granted b.cpu events outB ∧
      NativeResult a outA ∧ NativeResult b outB ∧ events.length ≤ 25033 := by
  obtain ⟨front, preA, preB, preCount⟩ :=
    prefix_matched a.prefix b.prefix (a.pc.trans b.pc.symm) same.stack same.seedPointer a.live b.live
  let callA := a.callerEntry preA
  let callB := b.callerEntry preB
  have childStack := a.shaData.stack.trans ((congrArg (· - 128#64) same.stack).trans b.shaData.stack.symm)
  have childDescriptor := a.shaData.descriptor.trans ((congrArg (· - 120#64) same.stack).trans b.shaData.descriptor.symm)
  have childOut := a.shaData.output.trans (same.outputPointer.trans b.shaData.output.symm)
  obtain ⟨middle, digestA, digestB, hashA, hashB, resultA, resultB, hashCount⟩ :=
    Crypto.SHA512Blocks.X86_64.Caller.Seed.matched callA callB childStack childDescriptor childOut
  have grantsA := caller_granted callA
  have grantsB := caller_granted callB
  have throughA := preA.append (Replay.fromSHA hashA ⟨grantsA.1, grantsA.2.1, grantsA.2.2⟩)
  have throughB := preB.append (Replay.fromSHA hashB ⟨grantsB.1, grantsB.2.1, grantsB.2.2⟩)
  have tailA := a.finish resultA throughA (fun i => hashA.keepsReadOnly _ (a.savedAway i))
  have tailB := b.finish resultB throughB (fun i => hashB.keepsReadOnly _ (b.savedAway i))
  have digestPC : digestA.rip = digestB.rip :=
    (resultA.abi.returnPC.trans a.callReturn).trans (resultB.abi.returnPC.trans b.callReturn).symm
  have digestSP : digestA.regs.get .rsp = digestB.regs.get .rsp :=
    resultA.abi.stack.trans ((congrArg (· + 8#64) childStack).trans resultB.abi.stack.symm)
  have digestOutput : digestA.regs.get .rbx = digestB.regs.get .rbx :=
    (a.outputHeld resultA.abi).trans (same.outputPointer.trans (b.outputHeld resultB.abi).symm)
  have clipPC := (clamp_control digestA resultA.abi.live).2.trans
    ((congrArg (· + 11#64) digestPC).trans (clamp_control digestB resultB.abi.live).2.symm)
  obtain ⟨last, suffixA, suffixB, tailCount⟩ := suffix_matched tailA.clamp tailB.clamp tailA.restore tailB.restore
    digestPC digestOutput digestSP clipPC
  have doneA := throughA.append suffixA
  have doneB := throughB.append suffixB
  exact ⟨_, _, _, doneA, doneB, foldResult doneA tailA, foldResult doneB tailB, by
    simp only [List.length_append]; omega⟩

private theorem Invocation.codeOwned {base : Val} {windows : LinkProfile} (c : Invocation base windows) :
    ∀ r, ownedCode windows base c.scope r := by
  intro r
  cases r with
  | none =>
    intro j h
    exact .inl (.inr (.inr (.inl (caller_region_contains_offset _ c.rootValid j h))))
  | some child =>
    intro j h
    have fit : child.offset + child.width ≤ 2624 := by cases child <;> decide +kernel
    apply Or.inl
    apply Or.inr
    apply Or.inr
    apply Or.inr
    change (shaImage windows base).Contains (child.address _ + _)
    rw [Routine.address, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.shaValid _ (by change child.offset + j < 2624; omega)

private theorem lift_native {base : Val} {windows : LinkProfile} (c : Invocation base windows) (env : Environment c.scope)
    {serial : Cpu} {events : List Event} (path : Replay windows base c.granted c.cpu events serial)
    (result : NativeResult c serial) :
    ∃ out, (specification windows).scheduled c env events out ∧ NativeResult c out := by
  obtain ⟨memory, scheduled, held⟩ := path.scheduled c.scoped c.codeOwned env 0 c.cpu.mem (fun _ _ => rfl)
  refine ⟨_, scheduled.widen c.flows, ⟨⟨result.abi.stack, result.abi.returnPC, result.abi.saved, result.abi.status, result.abi.live, result.abi.platform⟩, ?_, ?_, ?_⟩⟩
  · intro i
    let p := c.cpu.regs.get .rsi + BitVec.ofNat 64 i.val
    have within : (outputRegion c.cpu).Contains p :=
      caller_region_contains_offset _ c.outputValid i.val (by change i.val < 64; have := i.isLt; omega)
    exact (held p (.inr (.inl within))).trans (result.scalar i)
  · intro i
    let p := c.cpu.regs.get .rsi + BitVec.ofNat 64 (32 + i.val)
    have within : (outputRegion c.cpu).Contains p :=
      caller_region_contains_offset _ c.outputValid _ (by change 32 + i.val < 64; have := i.isLt; omega)
    exact (held p (.inr (.inl within))).trans (result.noncePrefix i)
  · intro p anchor
    exact (held p (.inl anchor)).trans (result.shared p anchor)

private theorem complete (windows : LinkProfile) : (specification windows).Complete := by
  intro base call env
  have same : call.PubliclyAgrees call := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨events, _, _, serial, _, result, _, bound⟩ := paired same
  obtain ⟨out, native, contract⟩ := lift_native call env serial result
  exact ⟨out, events, native, bound, contract, fun e found access member =>
    (List.mem_singleton.mp member).symm ▸ serial.borrowed call.scoped e found⟩

private theorem timing (windows : LinkProfile) : (specification windows).Timing := by
  intro base a b envA envB agree _
  obtain ⟨events, _, _, serialA, serialB, resultA, resultB, count⟩ :=
    paired (show a.PubliclyAgrees b from agree)
  obtain ⟨outA, nativeA, _⟩ := lift_native a envA serialA resultA
  obtain ⟨outB, nativeB, _⟩ := lift_native b envB serialB resultB
  exact ⟨outA, outB, events, events.length, ⟨nativeA, rfl, count⟩, ⟨nativeB, rfl, count⟩⟩

namespace ed25519_expand

def requirements (windows : LinkProfile) : Stateless.Requirements := (specification windows).requirements

theorem equal (windows : LinkProfile) : Stateless.Equal (requirements windows) :=
  (specification windows).equal (complete windows) (timing windows) (fun _ => ()) (fun h => h.1)

end ed25519_expand
end Crypto.Ed25519.Expand.X86_64
