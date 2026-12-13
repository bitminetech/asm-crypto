import Proofs.ChaCha20.X86XorPrefix
import Proofs.ChaCha20.X86XorEqual

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64 (DataByte Environment Event ReportedAccess byteView byteView_read)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

def xorCounterRegion (s : Cpu) : Region := ⟨xorCounterAddress s, 4⟩
def xorCountRegion (s : Cpu) : Region := ⟨xorCountAddress s, 8⟩

def xorBufferScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (xorCounterRegion s).Contains p ∨ (xorCountRegion s).Contains p ∨
    (xorScope base (xorBufferState s)).shared p
  exclusive := (xorScope base (xorBufferState s)).exclusive

def xorBorrowedAuthority (base : Val) (s : Cpu) (a : Authority) : Authority where
  readable p := a.readable p ∧ (xorBufferScope base s).protected p
  writable p := a.writable p ∧ (xorBufferScope base s).exclusive p
  executable p := a.executable p ∧
    ((blockImageRegion base).Contains p ∨ (xorImageRegion base).Contains p)

structure XorBufferCall (base : Val) where
  cpu : Cpu
  pc : cpu.rip = atByte base xorOffset
  code : LinkedImage base cpu
  inputExtent : (xorInputRegion (xorBufferState cpu)).Valid
  outputExtent : (xorOutputRegion (xorBufferState cpu)).Valid
  frameExtent : (xorFrameRegion (xorBufferState cpu)).Valid
  counterExtent : (xorCounterRegion cpu).Valid
  countExtent : (xorCountRegion cpu).Valid
  blockExtent : (blockImageRegion base).Valid
  wrapperExtent : (xorImageRegion base).Valid
  aligned : ∀ r ∈ ([.rdi, .rsi, .rdx, .rcx, .r8, .r9] : List GPR), (cpu.regs.get r).toNat % 8 = 0
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  separated : ∀ p, (xorBufferScope base cpu).exclusive p → ¬(xorBufferScope base cpu).shared p
  outputApart : (xorOutputRegion (xorBufferState cpu)).Disjoint (xorFrameRegion (xorBufferState cpu))
  authority : Authority
  execution : ∀ p, linkedImageByte base p → canonical p = true ∧ authority.executable p
  counterRead : RegionGrants authority false (xorCounterAddress cpu) 4
  countRead : RegionGrants authority false (xorCountAddress cpu) 8
  body : XorReplayResources base (xorBufferState cpu) (xorBorrowedAuthority base cpu authority)

def XorBufferCall.Environment {base : Val} (c : XorBufferCall base) :=
  Crypto.X86_64.Environment (xorBufferScope base c.cpu)

private theorem borrowed_rights {base : Val} (c : XorBufferCall base) :
    ScopedAuthority (xorBufferScope base c.cpu) (xorBorrowedAuthority base c.cpu c.authority) := by
  refine ⟨fun _ h => h.2, fun _ h => h.2, ?_⟩
  intro p grant
  rcases grant.2 with block | wrapper
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl block)))))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl wrapper))))))))

private theorem image_borrow {base : Val} (c : XorBufferCall base) (p : Val)
    (span : linkedImageByte base p) :
    (blockImageRegion base).Contains p ∨ (xorImageRegion base).Contains p := by
  rcases span with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact .inl (caller_region_contains_offset _ c.blockExtent i hi)
  · exact .inr (caller_region_contains_offset _ c.wrapperExtent i hi)

private theorem prefix_data {base : Val} (c : XorBufferCall base) :
    permittedData (xorBorrowedAuthority base c.cpu c.authority) (observations xorPrefix c.cpu) := by
  have live : c.cpu.ms = none := c.body.entry.live
  rw [xor_prefix_events _ live]
  intro e event a access p byte
  simp only [xorPrefixEvents, List.mem_cons, List.not_mem_nil, or_false] at event
  rcases event with rfl | rfl | rfl | rfl
  · simp only [List.mem_singleton] at access
    subst a
    obtain ⟨i, hi, rfl⟩ := byte
    exact ⟨(c.counterRead i hi).1, (c.counterRead i hi).2,
      .inl (.inl (caller_region_contains_offset _ c.counterExtent i hi))⟩
  · simp only [List.mem_singleton] at access
    subst a
    obtain ⟨i, hi, rfl⟩ := byte
    exact ⟨(c.countRead i hi).1, (c.countRead i hi).2,
      .inl (.inr (.inl (caller_region_contains_offset _ c.countExtent i hi)))⟩
  · contradiction
  · contradiction

def xorWholePath (s : Cpu) : List Instr := xorPrefix ++ xorPath (xorBufferState s)

def xorWholeRun (s : Cpu) : Cpu := runXor (xorBufferState s)

theorem xor_buffer_serial_frame {base : Val} (c : XorBufferCall base) (p : Val)
    (frame : ¬(xorFrameRegion (xorBufferState c.cpu)).Contains p)
    (target : ¬(xorOutputRegion (xorBufferState c.cpu)).Contains p) :
    (xorWholeRun c.cpu).mem.read p = c.cpu.mem.read p :=
  (xor_serial _ c.body.entry).exterior p
    (Crypto.ARM64.Imported.caller_outside_delta _ c.frameExtent p frame)
    (Crypto.ARM64.Imported.caller_outside_delta _ c.outputExtent p target)

theorem xor_whole_path {base : Val} (c : XorBufferCall base) :
    LinkedPath base c.cpu (xorWholePath c.cpu) (xorWholeRun c.cpu) :=
  (xor_prefix_path base c.cpu c.pc c.body.entry.live).append (xor_path _ c.body.entry c.body.pc)

private theorem ScheduledLinkedExecution.ambient {base : Val} {s out : Cpu} {a : Authority}
    {initial : Cpu} {env : Environment (xorBufferScope base initial)} {tick : Nat} {events : List Event}
    (run : ScheduledLinkedExecution base (xorBorrowedAuthority base initial a) env tick s events out) :
    ScheduledLinkedExecution base a env tick s events out := by
  induction run with
  | nil => exact .nil _ _
  | step live fetch observe grants rest ih =>
    apply ScheduledLinkedExecution.step live fetch observe _ ih
    refine ⟨fun p h => ⟨(grants.1 p h).1, (grants.1 p h).2.1⟩, ?_⟩
    intro access seen p inside
    have ⟨canon, grant⟩ := grants.2 access seen p inside
    refine ⟨canon, ?_⟩
    by_cases write : access.write = true
    · simp only [write, if_true] at grant ⊢
      exact grant.1
    · simp only [write, if_false] at grant ⊢
      exact grant.1

structure XorBufferResult {base : Val} (c : XorBufferCall base) (out : Cpu) : Prop where
  output : Crypto.Reference.chacha20Xor (readBytes (byteView c.cpu.mem) (c.cpu.regs.get .rdi) 32)
    (UInt32.ofBitVec ((c.cpu.mem.readSize .d (xorCounterAddress c.cpu)).setWidth 32))
    (readBytes (byteView c.cpu.mem) (c.cpu.regs.get .rsi) 12)
    (buffer (byteView c.cpu.mem) (c.cpu.regs.get .rcx) (c.cpu.mem.readSize .q (xorCountAddress c.cpu)).toNat) =
      .ok (buffer (byteView out.mem) (c.cpu.regs.get .r9) (c.cpu.mem.readSize .q (xorCountAddress c.cpu)).toNat)
  returns : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  status : out.regs.get .rax = 0#64
  saves : ∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)
  platform : blockPlatform out = blockPlatform c.cpu
  vectors : ∀ r, savedVector r = true → out.getXmm r = c.cpu.getXmm r
  readonly : ∀ p, (xorBufferScope base c.cpu).shared p → out.mem.read p = c.cpu.mem.read p

private theorem xor_whole_data {base : Val} (c : XorBufferCall base) :
    permittedData (xorBorrowedAuthority base c.cpu c.authority) (observations (xorWholePath c.cpu) c.cpu) := by
  rw [xorWholePath, observations_append, xor_prefix_effect c.cpu c.body.entry.live, data_append]
  exact ⟨prefix_data c, xor_data c.body⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6200000 in
theorem xor_buffer_schedule {base : Val} (c : XorBufferCall base) (env : c.Environment) :
    ∃ out, ScheduledLinkedExecution base c.authority env 0 c.cpu (observations (xorWholePath c.cpu) c.cpu) out ∧
      XorBufferResult c out ∧
      ∀ e ∈ observations (xorWholePath c.cpu) c.cpu,
        CallAccess (xorBufferScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have path := xor_whole_path c
  have value := xor_serial (xorBufferState c.cpu) c.body.entry
  have data := xor_whole_data c
  have rights := borrowed_rights c
  have codeGrants : ∀ p, linkedImageByte base p → canonical p = true ∧
      (xorBorrowedAuthority base c.cpu c.authority).executable p :=
    fun p hit => ⟨(c.execution p hit).1, (c.execution p hit).2, image_borrow c p hit⟩
  have replay := path.replay (authority := xorBorrowedAuthority base c.cpu c.authority) c.code value.live
    (fun e member => ⟨path.fetch_grants codeGrants e member, data e member⟩)
    (fun p hit write => c.separated p write.2 (by
      rcases image_borrow c p hit with block | wrapper
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl block))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl wrapper)))))))))
  obtain ⟨final, native, agreement⟩ := replay.schedule env rights 0 c.cpu.mem
    (KeepsBorrowed.refl (xorBufferScope base c.cpu) c.cpu.mem.read) value.live
  obtain ⟨platform, registers⟩ := replay.context
  have output : buffer (byteView (xorWholeRun c.cpu).mem) (xorOutputRegion (xorBufferState c.cpu)).base
        (xorOutputRegion (xorBufferState c.cpu)).bytes =
      buffer (byteView final) (xorOutputRegion (xorBufferState c.cpu)).base
        (xorOutputRegion (xorBufferState c.cpu)).bytes := by
    unfold buffer
    apply congrArg ByteArray.mk
    apply congrArg Vector.toArray
    apply Vector.ext
    intro i hi
    have onTarget := caller_region_contains_offset _ c.outputExtent i hi
    have same := agreement _ (.inr (.inl onTarget))
    simpa only [readBytes, Vector.getElem_ofFn, byteView_read, atByte] using congrArg UInt8.ofBitVec same.symm
  refine ⟨_, native.ambient, ⟨?_, ?_, ?_, value.live, value.status, ?_, platform, registers, ?_⟩,
    replay.borrowed_accesses rights⟩
  · have ref := value.reference
    change _ = Except.ok (buffer (byteView (xorWholeRun c.cpu).mem) (xorOutputRegion (xorBufferState c.cpu)).base
      (xorOutputRegion (xorBufferState c.cpu)).bytes) at ref
    rw [output] at ref
    simpa (config := {decide := true}) only [xorBufferState, xorOutputRegion, Regs.get_set_ne, Regs.get_set_same,
      BitVec.setWidth_setWidth] using ref
  · simpa (config := {decide := true}) only [xorBufferState, Regs.get_set_ne] using value.returns
  · simpa (config := {decide := true}) only [xorBufferState, Regs.get_set_ne] using value.stack
  · intro i
    have reg : ∀ j : Fin 6, let r := Crypto.X86_64.savedReg j
        .rdx ≠ r ∧ .r10 ≠ r ∧ .r8 ≠ r ∧ .r9 ≠ r := by decide +kernel
    obtain ⟨rdx, r10, r8, r9⟩ := reg i
    refine (value.saves i).trans ?_
    simp (disch := assumption) only [xorBufferState, Regs.get_set_ne]
  · intro p held
    have readonly : ¬(xorBorrowedAuthority base c.cpu c.authority).writable p :=
      fun h => c.separated p h.2 held
    exact (agreement p (.inl held)).trans (replay.keeps_unwritable p readonly)

structure SameXorBuffers (a b : Cpu) : Prop where
  pc : a.rip = b.rip
  counter : xorCounterAddress a = xorCounterAddress b
  count : xorCountAddress a = xorCountAddress b
  stream : SameXorInputs (xorBufferState a) (xorBufferState b)

def xorBufferSpecification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := XorBufferCall
  Environment := XorBufferCall.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => xorBufferScope base c.cpu
  accesses := fun e => [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess := fun env => env.event
  permittedEnvironment := fun env => env.permitted
  result := XorBufferResult
  stepBound := fun c => 28 + (blockPath.length + 399) * ((streamLength (streamSetup (xorBufferState c.cpu)) + 63) / 64)
  scheduled := fun {base} c env events out => ScheduledLinkedExecution base c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    ScheduledLinkedExecution base c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SameXorBuffers a.cpu b.cpu

namespace chacha20_xor

def requirements : Stateless.Requirements := xorBufferSpecification.requirements

set_option maxRecDepth 8192 in
theorem equal : Stateless.Equal requirements := by
  refine xorBufferSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out, actual, result, permitted⟩ := xor_buffer_schedule c env
    refine ⟨out, _, actual, ?_, result, ?_⟩
    · refine (observation_count (xorWholePath c.cpu) c.cpu).le.trans ?_
      have body := xor_path_bound (xorBufferState c.cpu)
      have head : xorPrefix.length = 4 := rfl
      change (xorWholePath c.cpu).length ≤ _
      rw [xorWholePath, List.length_append, head]
      change _ ≤ 28 + (blockPath.length + 399) * _
      omega
    · intro e member access listed
      exact (List.mem_singleton.mp listed).symm ▸ permitted e member
  · intro base a b envA envB same profile
    obtain ⟨outA, runA, _, _⟩ := xor_buffer_schedule a envA
    obtain ⟨outB, runB, _, _⟩ := xor_buffer_schedule b envB
    have trace : observations (xorWholePath a.cpu) a.cpu = observations (xorWholePath b.cpu) b.cpu := by
      rw [xorWholePath, xorWholePath, observations_append, observations_append,
        xor_prefix_effect a.cpu a.body.entry.live, xor_prefix_effect b.cpu b.body.entry.live,
        xor_prefix_events a.cpu a.body.entry.live, xor_prefix_events b.cpu b.body.entry.live,
        xor_public_trace same.stream a.body.entry b.body.entry a.body.pc]
      rw [xorPrefixEvents, xorPrefixEvents, same.pc, same.counter, same.count]
    rw [← trace] at runB
    exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
  · intro base c env profile events out cost execution
    exact execution.1

end chacha20_xor
end Crypto.ChaCha20.X86_64
