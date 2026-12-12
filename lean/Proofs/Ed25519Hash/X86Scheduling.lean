import Proofs.Ed25519Hash.X86Completed

namespace Crypto.Ed25519.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.Reference.Ed25519HashRFC (reference)
open Crypto.X86_64 (Event ReportedAccess Environment)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.SHA512Blocks.X86_64.Caller (AuthorityFlows)

def localGrants (profile : LinkProfile) (base : Val) (s : Cpu) (words extent : Nat)
    (physical : Authority) : Authority where
  readable p := physical.readable p ∧ (hashScope profile base s words extent).protected p
  writable p := physical.writable p ∧ (hashScope profile base s words extent).exclusive p
  executable p := physical.executable p ∧
    ((wrapperRegion profile base).Contains p ∨ (shaRegion profile base).Contains p)

theorem localGrants.scoped (profile : LinkProfile) (base : Val) (s : Cpu) (words extent : Nat)
    (physical : Authority) :
    ScopedAuthority (hashScope profile base s words extent) (localGrants profile base s words extent physical) :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inr (.inr (.inr (.inr h.2))))⟩

theorem localGrants.flows (profile : LinkProfile) (base : Val) (s : Cpu) (words extent : Nat)
    (physical : Authority) : AuthorityFlows (localGrants profile base s words extent physical) physical :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

structure NativeCall (profile : LinkProfile) (base : Val) where
  cpu : Cpu
  physical : Authority
  words : Nat
  prefixBytes : ByteArray
  message : ByteList
  extent : Nat
  stream : StreamingMemory profile base (localGrants profile base cpu words extent physical) cpu words
  msg : MessageMemory cpu (localGrants profile base cpu words extent physical) message extent
  final : FinalMemory profile base (localGrants profile base cpu words extent physical) cpu
  close : ReturnMemory profile base (localGrants profile base cpu words extent physical) cpu
  prefixLength : prefixBytes.size = 8 * words
  prefixData : ∀ i : Fin prefixBytes.size,
    cpu.mem.read (cpu.regs.get .rdi + BitVec.ofNat 64 i.val) = prefixBytes[i.val]!.toBitVec
  total : prefixBytes.size + message.bytes.size < 2^64
  outputPrefix : (outputRegion cpu).Disjoint (prefixRegion cpu words)
  outputLength : (outputRegion cpu).Disjoint (countRegion cpu)
  outputMessage : (outputRegion cpu).Disjoint ⟨cpu.regs.get .rdx, extent⟩

def NativeCall.scope {profile base} (c : NativeCall profile base) :=
  hashScope profile base c.cpu c.words c.extent

def NativeCall.env {profile base} (c : NativeCall profile base) := Environment c.scope

theorem NativeCall.separated {profile base} (c : NativeCall profile base) :
    ∀ p, c.scope.shared p → ¬c.scope.exclusive p := by
  intro p shared exclusive
  rcases exclusive with frame | dest
  · rcases shared with pref | length | message | link | wrapper | sha
    · exact c.stream.prefixFrame p ⟨frame, pref⟩
    · exact c.stream.countFrame p ⟨frame, length⟩
    · exact c.msg.separate p ⟨frame, message⟩
    · exact c.close.linkFrame p ⟨link, frame⟩
    · exact c.stream.stackWrapper p ⟨frame, wrapper⟩
    · exact c.stream.initLink.stackCode p ⟨frame, sha⟩
  · rcases shared with pref | length | message | link | wrapper | sha
    · exact c.outputPrefix p ⟨dest, pref⟩
    · exact c.outputLength p ⟨dest, length⟩
    · exact c.outputMessage p ⟨dest, message⟩
    · exact c.close.linkOutput p ⟨link, dest⟩
    · exact c.close.outputWrapper p ⟨dest, wrapper⟩
    · exact c.final.outputCode p ⟨dest, sha⟩

structure SamePublic {profile base} (a b : NativeCall profile base) : Prop where
  words : a.words = b.words
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  returnPC : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)
  prefixPtr : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi
  lengthPtr : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi
  messagePtr : a.cpu.regs.get .rdx = b.cpu.regs.get .rdx
  outputPtr : a.cpu.regs.get .rcx = b.cpu.regs.get .rcx
  descriptorOffset : a.message.offset = b.message.offset
  messageLength : a.message.bytes.size = b.message.bytes.size

private theorem NativeCall.wx {profile base} (c : NativeCall profile base) :
    ∀ p, (localGrants profile base c.cpu c.words c.extent c.physical).executable p →
      ¬(localGrants profile base c.cpu c.words c.extent c.physical).writable p := by
  intro p exec write
  rcases exec.2 with wrapper | sha <;> rcases write.2 with frame | output
  · exact c.stream.stackWrapper p ⟨frame, wrapper⟩
  · exact c.close.outputWrapper p ⟨output, wrapper⟩
  · exact c.stream.initLink.stackCode p ⟨frame, sha⟩
  · exact c.final.outputCode p ⟨output, sha⟩

structure ScheduledResult {profile base} (c : NativeCall profile base) (out : Cpu) : Prop where
  result : HashResult c.cpu out c.prefixBytes c.message.bytes
  shared : ∀ p, c.scope.shared p → out.mem.read p = c.cpu.mem.read p

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1800000 in
private theorem liftHash {profile base} (c : NativeCall profile base) (env : c.env) (tick : Nat)
    {events serial} (run : Replay profile base (localGrants profile base c.cpu c.words c.extent c.physical)
      c.cpu events serial)
    (result : HashResult c.cpu serial c.prefixBytes c.message.bytes) :
    ∃ out, Schedule profile base c.physical env tick c.cpu events out ∧ ScheduledResult c out ∧
      ∀ e ∈ events, CallAccess c.scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  have admitted := localGrants.scoped profile base c.cpu c.words c.extent c.physical
  have eventsOK := run.borrowed admitted
  obtain ⟨memory, path, same⟩ := run.scheduled admitted (hashCode c.stream.wrapperValid c.stream.initLink.imageValid)
    env tick c.cpu.mem (fun _ _ => rfl)
  refine ⟨_, path.widen (localGrants.flows _ _ _ _ _ _), ⟨result.withMemory c.final.outputValid same, ?_⟩, eventsOK⟩
  intro p shared
  refine (same p (.inl shared)).trans (run.frame p ?_)
  intro e hit writes
  exact c.separated p shared ((eventsOK e hit).2.1 _ writes)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2200000 in
theorem hash_native_matched {profile base} (a b : NativeCall profile base) (pub : SamePublic a b) :
    ∃ events outA outB,
      Replay profile base (localGrants profile base a.cpu a.words a.extent a.physical)
        a.cpu events outA ∧
      Replay profile base (localGrants profile base b.cpu b.words b.extent b.physical)
        b.cpu events outB ∧
      HashResult a.cpu outA a.prefixBytes a.message.bytes ∧
      HashResult b.cpu outB b.prefixBytes b.message.bytes ∧
      events.length ≤ 13000 * a.message.bytes.size + 930000 := by
  have link : canonical (base + 79#64) = true := (a.stream.code.code 79 (by cases profile <;> decide +kernel)).1
  let rightRights (words : Nat) := localGrants profile base b.cpu words b.extent b.physical
  have rs : StreamingMemory profile base (rightRights a.words) b.cpu a.words :=
    (congrArg (fun w => StreamingMemory profile base (rightRights w) b.cpu w) pub.words).mpr b.stream
  have rm : MessageMemory b.cpu (rightRights a.words) b.message b.extent :=
    (congrArg (fun w => MessageMemory b.cpu (rightRights w) b.message b.extent) pub.words).mpr b.msg
  have rf : FinalMemory profile base (rightRights a.words) b.cpu :=
    (congrArg (fun w => FinalMemory profile base (rightRights w) b.cpu) pub.words).mpr b.final
  have rc : ReturnMemory profile base (rightRights a.words) b.cpu :=
    (congrArg (fun w => ReturnMemory profile base (rightRights w) b.cpu) pub.words).mpr b.close
  have rwx : ∀ p, (rightRights a.words).executable p → ¬(rightRights a.words).writable p :=
    (congrArg (fun w => ∀ p, (rightRights w).executable p → ¬(rightRights w).writable p) pub.words).mpr b.wx
  have rlen : b.prefixBytes.size = 8 * a.words :=
    (congrArg (fun w => b.prefixBytes.size = 8 * w) pub.words).mpr b.prefixLength
  obtain ⟨events, serialA, serialB, ra, rb, qa, qb, work⟩ :=
    hash_serial_matched a.stream rs a.msg rm a.final rf a.close rc
      a.prefixLength rlen a.prefixData b.prefixData a.total b.total link
      a.wx rwx pub.stack pub.prefixPtr pub.lengthPtr pub.messagePtr pub.outputPtr
      pub.descriptorOffset pub.messageLength
  have restored : Replay profile base (rightRights b.words) b.cpu events serialB :=
    (congrArg (fun w => Replay profile base (rightRights w) b.cpu events serialB)
      pub.words).mp rb
  exact ⟨events, serialA, serialB, ra, restored, qa, qb, work⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2200000 in
theorem hash_scheduled_matched {profile base} (a b : NativeCall profile base) (pub : SamePublic a b)
    (envA : a.env) (envB : b.env) (tickA tickB : Nat) :
    ∃ events outA outB, Schedule profile base a.physical envA tickA a.cpu events outA ∧
      Schedule profile base b.physical envB tickB b.cpu events outB ∧
      ScheduledResult a outA ∧ ScheduledResult b outB ∧
      (∀ e ∈ events, CallAccess a.scope (ReportedAccess e.1 e.2.1 e.2.2) ∧
        CallAccess b.scope (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      events.length ≤ 13000 * a.message.bytes.size + 930000 := by
  obtain ⟨events, _, _, left, right, resultA, resultB, work⟩ := hash_native_matched a b pub
  obtain ⟨outA, pathA, resultA, boundsA⟩ := liftHash a envA tickA left resultA
  obtain ⟨outB, pathB, resultB, boundsB⟩ := liftHash b envB tickB right resultB
  exact ⟨events, outA, outB, pathA, pathB, resultA, resultB, fun e seen => ⟨boundsA e seen, boundsB e seen⟩, work⟩

end Crypto.Ed25519.Hash.X86_64
