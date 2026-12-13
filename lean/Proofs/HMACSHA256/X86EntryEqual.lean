import Proofs.HMACSHA256.X86EntryProfileSchedule
import Proofs.StatelessBaseline

namespace Crypto.HMACSHA256.X86_64.hmac_sha256

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset memoryBytes32)
open KeyProfile

structure Invocation (fast : Bool) (os : System) (base : Val) where
  state : Cpu
  input : ByteList
  message : ByteList
  keyExtent : Nat
  messageExtent : Nat
  capacity : Nat
  authority : Authority
  caller : ProfileEntryCaller fast os base state input message keyExtent messageExtent capacity authority

abbrev Invocation.Scope {fast os base} (c : Invocation fast os base) :=
  profileEntryScope fast os base c.state c.keyExtent c.messageExtent c.capacity

abbrev Invocation.Environment {fast os base} (c : Invocation fast os base) :=
  Crypto.X86_64.Environment c.Scope

def identityEnvironment {fast os base} (c : Invocation fast os base) : c.Environment where
  memory _ s := s.mem
  event _ _ := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  keeps _ _ _ _ := rfl
  permitted _ _ := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

def Invocation.Execution {fast os base} (c : Invocation fast os base) (env : c.Environment)
    (tick : Nat) (out : Cpu) (trace : List Event) : Prop :=
  EntryScheduled fast os base c.state c.keyExtent c.messageExtent c.capacity c.authority env tick c.state trace out ∧
  (∀ e ∈ trace, CallAccess c.Scope (ReportedAccess e.1 e.2.1 e.2.2)) ∧
  trace.getLast? = (entryShortTail base c.state).getLast?

structure Invocation.Result {fast os base} (c : Invocation fast os base) (out : Cpu) : Prop where
  status : out.regs.get .rax = BitVec.ofNat 64 (hmacSha256 c.input c.message c.capacity).status
  live : out.ms = none
  stack : out.regs.get .rsp = c.state.regs.get .rsp + 8#64
  link : out.rip = c.state.mem.readSize .q (c.state.regs.get .rsp)
  registers : ∀ i : Fin 6, out.regs.get (savedReg i) = c.state.regs.get (savedReg i)
  platform : FinishSHAPlatform out = FinishSHAPlatform c.state
  failure : c.capacity < hmacScratchRequired c.message →
    ∀ p, c.Scope.protected p → ¬ (entrySaved c.state).Contains p → out.mem.read p = c.state.mem.read p
  digest : hmacScratchRequired c.message ≤ c.capacity →
    memoryBytes32 (byteView out.mem) (c.state.regs.get .rcx) =
      (EthLib.Cryptography.Hash.Hmac.hmac32 c.input.bytes c.message.bytes).map UInt8.toBitVec
  scratch : hmacScratchRequired c.message ≤ c.capacity →
    EncodedByteList (byteView out.mem) (c.state.regs.get .rdx + 8#64)
      (hmacInner c.message (hmacKey c.input) c.capacity)
  frame : ∀ p, c.Scope.protected p → ¬ (profileEntryWorkspace fast c.state).Contains p →
    ¬ (⟨c.state.regs.get .rdx + 8#64, 88 + c.message.bytes.size⟩ : Region).Contains p →
    ¬ (entryMac c.state).Contains p → out.mem.read p = c.state.mem.read p

def SamePublic {fast os base} (c d : Invocation fast os base) : Prop :=
  c.capacity = d.capacity ∧ EntryPublic c.state d.state c.input d.input c.message d.message ∧
  c.state.mem.readSize .q (c.state.regs.get .rsp) = d.state.mem.readSize .q (d.state.regs.get .rsp)

def Reference (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base),
    (∃ out trace, c.Execution (identityEnvironment c) 0 out trace ∧ c.Result out) ∧
    ∃ out, ProfileEntrySerial fast os base (profileEntryAuthority fast os base c.state c.keyExtent c.messageExtent c.capacity c.authority)
      c.state c.input c.message c.keyExtent c.capacity c.Scope out ∧
      ProfileEntryResult fast c.state out c.input c.message c.capacity

def Concurrency (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base) (env : c.Environment) (tick : Nat),
    ∃ out trace, c.Execution env tick out trace ∧ c.Result out

def PublicPair (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c d : Invocation fast os base) (_ : SamePublic c d)
    (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat),
    ∃ outC outD trace, c.Execution envC tickC outC trace ∧ d.Execution envD tickD outD trace ∧
      c.Result outC ∧ d.Result outD ∧ outC.rip = outD.rip

def Count (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base), ∃ bound : Nat,
    bound = entryInstructionCount fast os base c.state c.input c.message c.capacity ∧
    ∀ (d : Invocation fast os base) (_ : SamePublic c d) (env : d.Environment) (tick : Nat),
      ∃ out trace, d.Execution env tick out trace ∧ trace.length = bound

def Disclosure (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base) (env : c.Environment) (tick : Nat) {out trace}
    (_ : c.Execution env tick out trace),
      ∀ e ∈ trace, CallAccess c.Scope (ReportedAccess e.1 e.2.1 e.2.2)

def Effects (fast : Bool) (os : System) : Prop :=
  ∀ {base} (c : Invocation fast os base) (env : c.Environment) (tick : Nat) {out trace}
    (_ : c.Execution env tick out trace), ∀ e ∈ trace,
      (∀ s i, ¬ DataRace (ReportedAccess e.1 e.2.1 e.2.2) (env.event i s)) ∧
      (∀ p, ¬ (ReportedAccess e.1 e.2.1 e.2.2).releases p ∧ ¬ (ReportedAccess e.1 e.2.1 e.2.2).changesProtection p)

def requirements (fast : Bool) (os : System) : Stateless.Requirements where
  referenceAndSafety := Reference fast os
  concurrentExecution := Concurrency fast os
  publicControlAndAddresses := PublicPair fast os
  permittedDisclosures := Disclosure fast os
  instructionTiming := PublicPair fast os ∧ Count fast os
  leafAndEffects := Effects fast os

private theorem result_resumes {fast os base} (c : Invocation fast os base) (serial : Cpu) (mem : Mem)
    (result : ProfileEntryResult fast c.state serial c.input c.message c.capacity)
    (kept : KeepsBorrowed c.Scope serial.mem.read mem.read)
    (platform : FinishSHAPlatform serial = FinishSHAPlatform c.state) :
    c.Result {serial with mem := mem} := by
  refine ⟨result.status, result.live, result.stack, result.link, result.registers, platform,
    fun small p hp off => (kept p hp).trans (result.failure small p off), ?_, ?_,
    fun p hp stack scratch mac => (kept p hp).trans (result.frame p stack scratch mac)⟩
  · intro room
    rw [← result.digest room]
    apply Vector.ext
    intro i hi
    simp only [memoryBytes32, Vector.getElem_ofFn, byteView_read]
    exact kept _ (.inr (.inr (.inr (caller_region_contains_offset (entryMac c.state) c.caller.macValid i hi))))
  · intro room
    have fits : 8 + (c.capacity - 8) ≤ c.capacity := by have := c.caller.capacityMin; omega
    exact (result.inner room).preserved (hmacInner_layout _ _ _ room) (extent := c.capacity - 8) (by rfl)
      (regionSlice_valid _ 8 _ c.caller.scratchValid fits) (fun p hit =>
        congrArg (fun byte => some (none, byte)) (kept p (.inr (.inr (.inl
          (regionSlice_inside _ 8 _ c.caller.scratchValid fits p hit))))))

abbrev Invocation.Observed {fast os base} (c : Invocation fast os base) :=
  EntryTrace fast os base c.state c.input c.message c.keyExtent c.capacity
    (profileEntryAuthority fast os base c.state c.keyExtent c.messageExtent c.capacity c.authority)

private theorem observed_run {fast os base} (c : Invocation fast os base) (env : c.Environment) (tick : Nat) :
    ∃ out trace, c.Execution env tick out trace ∧ c.Result out ∧ c.Observed trace := by
  obtain ⟨serial, out, trace, steps, path, result, owned, ⟨mem, rfl, kept⟩, platform⟩ :=
    profile_entry_scheduled c.caller env tick
  exact ⟨_, trace, ⟨steps, owned, path.last_return⟩, result_resumes c serial mem result kept platform, path⟩

private theorem concurrent (fast : Bool) (os : System) : Concurrency fast os := by
  intro base c env tick
  obtain ⟨out, trace, run, result, _⟩ := observed_run c env tick
  exact ⟨out, trace, run, result⟩

private theorem pair (fast : Bool) (os : System) : PublicPair fast os := by
  intro base c d same envC envD tickC tickD
  obtain ⟨outC, traceC, left, resultC, pathC⟩ := observed_run c envC tickC
  obtain ⟨outD, traceD, right, resultD, pathD⟩ := observed_run d envD tickD
  unfold Invocation.Observed at pathC pathD
  have traceEq := (same.1 ▸ pathC).same_trace pathD same.2.1
  exact ⟨outC, outD, traceC, left, traceEq.symm ▸ right, resultC, resultD,
    resultC.link.trans (same.2.2.trans resultD.link.symm)⟩

theorem equal (fast : Bool) (os : System) : Stateless.Equal (requirements fast os) where
  referenceAndSafety := by
    intro base c
    exact ⟨concurrent fast os c (identityEnvironment c) 0, profile_entry_serial fast os base c.state c.input c.message
      c.keyExtent c.messageExtent c.capacity _ (profile_entry_narrowed c.caller) (profile_entry_no_code_write c.caller)⟩
  concurrentExecution := concurrent fast os
  publicControlAndAddresses := pair fast os
  permittedDisclosures := by intro base c env tick out trace run; exact run.2.1
  instructionTiming := by
    refine ⟨pair fast os, ?_⟩
    intro base c
    obtain ⟨_, trace, _, _, path⟩ := observed_run c (identityEnvironment c) 0
    refine ⟨trace.length, path.length_eq, ?_⟩
    intro d same env tick
    obtain ⟨out, other, run, _, path'⟩ := observed_run d env tick
    unfold Invocation.Observed at path path'
    exact ⟨out, other, run, congrArg List.length ((same.1 ▸ path).same_trace path' same.2.1).symm⟩
  leafAndEffects := by
    intro base c env tick out trace run e member
    have owned := run.2.1 e member
    exact ⟨fun s i => borrow_accesses_race_free _ _ _ owned (env.permitted i s),
      fun p => ⟨owned.2.2.1 p, owned.2.2.2 p⟩⟩

end Crypto.HMACSHA256.X86_64.hmac_sha256
