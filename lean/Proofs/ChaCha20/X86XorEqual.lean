import Proofs.ChaCha20.X86BlockEqual
import Proofs.ChaCha20.X86XorGrants
import Proofs.ChaCha20.X86XorABI
import Proofs.ChaCha20.X86XorBounds

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Environment Event ReportedAccess byteView byteView_read)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

def xorInputRegion (s : Cpu) : Region := ⟨s.regs.get .rcx, (s.regs.get .r9).toNat⟩
def xorOutputRegion (s : Cpu) : Region := ⟨s.regs.get .r8, (s.regs.get .r9).toNat⟩
def xorKeyRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def xorNonceRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 12⟩
def xorImageRegion (base : Val) : Region := ⟨atByte base xorOffset, xorSize⟩
def xorFrameRegion (s : Cpu) : Region := ⟨s.regs.get .rsp - 128#64, 128⟩

def xorScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (xorKeyRegion s).Contains p ∨ (xorNonceRegion s).Contains p ∨ (xorInputRegion s).Contains p ∨
    (blockLinkRegion s).Contains p ∨ (blockImageRegion base).Contains p ∨ (xorImageRegion base).Contains p ∨
    (blockLiteralRegion base).Contains p
  exclusive p := (xorOutputRegion s).Contains p ∨ (xorFrameRegion s).Contains p

structure XorInvocation (base : Val) where
  cpu : Cpu
  pc : cpu.rip = atByte base xorBodyOffset
  code : LinkedImage base cpu
  entry : XorEntry cpu
  inputExtent : (xorInputRegion cpu).Valid
  outputExtent : (xorOutputRegion cpu).Valid
  keyExtent : (xorKeyRegion cpu).Valid
  nonceExtent : (xorNonceRegion cpu).Valid
  frameExtent : (xorFrameRegion cpu).Valid
  returnExtent : (blockLinkRegion cpu).Valid
  blockExtent : (blockImageRegion base).Valid
  wrapperExtent : (xorImageRegion base).Valid
  literalExtent : (blockLiteralRegion base).Valid
  inputAligned : (cpu.regs.get .rcx).toNat % 8 = 0
  outputAligned : (cpu.regs.get .r8).toNat % 8 = 0
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  separated : ∀ p, (xorScope base cpu).exclusive p → ¬(xorScope base cpu).shared p
  targetFrame : (xorOutputRegion cpu).Disjoint (xorFrameRegion cpu)
  authority : Authority
  scopeRights : ScopedAuthority (xorScope base cpu) authority
  execImage : ∀ p, linkedImageByte base p → canonical p = true ∧ authority.executable p
  readFrame : RegionGrants authority false (cpu.regs.get .rsp - 128#64) 128
  writeFrame : RegionGrants authority true (cpu.regs.get .rsp - 128#64) 128
  link : RegionGrants authority false (cpu.regs.get .rsp) 8
  stream : StreamAuthority base (streamSetup cpu) authority

def XorInvocation.Environment {base : Val} (c : XorInvocation base) :=
  Crypto.X86_64.Environment (xorScope base c.cpu)

private theorem XorInvocation.image_readonly {base : Val} (c : XorInvocation base) :
    ∀ p, linkedImageByte base p → ¬c.authority.writable p := by
  intro p image writes
  apply c.separated p (c.scopeRights.write p writes)
  rcases image with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact .inr (.inr (.inr (.inr (.inl (caller_region_contains_offset _ c.blockExtent j hj)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (caller_region_contains_offset _ c.wrapperExtent j hj))))))

structure NativeXorResult {base : Val} (c : XorInvocation base) (out : Cpu) : Prop where
  output : Crypto.Reference.chacha20Xor (readBytes (byteView c.cpu.mem) (c.cpu.regs.get .rdi) 32)
    (UInt32.ofBitVec ((c.cpu.regs.get .rdx).setWidth 32)) (readBytes (byteView c.cpu.mem) (c.cpu.regs.get .rsi) 12)
    (buffer (byteView c.cpu.mem) (c.cpu.regs.get .rcx) (c.cpu.regs.get .r9).toNat) =
      .ok (buffer (byteView out.mem) (c.cpu.regs.get .r8) (c.cpu.regs.get .r9).toNat)
  returns : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saves : ∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)
  platform : blockPlatform out = blockPlatform c.cpu
  vectors : ∀ r, savedVector r = true → out.getXmm r = c.cpu.getXmm r
  readonly : ∀ p, (xorScope base c.cpu).shared p → out.mem.read p = c.cpu.mem.read p

attribute [local irreducible] execute runXor runChunks xorPath

structure XorReplayResources (base : Val) (s : Cpu) (authority : Authority) : Prop where
  pc : s.rip = atByte base xorBodyOffset
  entry : XorEntry s
  readFrame : RegionGrants authority false (s.regs.get .rsp - 128#64) 128
  writeFrame : RegionGrants authority true (s.regs.get .rsp - 128#64) 128
  link : RegionGrants authority false (s.regs.get .rsp) 8
  stream : StreamAuthority base (streamSetup s) authority

theorem XorInvocation.replayResources {base : Val} (c : XorInvocation base) :
    XorReplayResources base c.cpu c.authority :=
  ⟨c.pc, c.entry, c.readFrame, c.writeFrame, c.link, c.stream⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4800000 in
theorem xor_data {base : Val} {s : Cpu} {authority : Authority} (c : XorReplayResources base s authority) :
    permittedData authority (observations (xorPath s) s) := by
  let setup := streamSetup s
  let count := (streamLength setup + 63) / 64
  let done := runChunks count setup
  have prepared : setup.rip = atByte base (xorBodyOffset + 0x20) := by
    change (streamSetup s).rip = _
    rw [stream_setup_pc _ c.entry.live, c.pc]
    exact atByte_add base xorBodyOffset 32
  have body := chunks_path count setup c.entry.stream rfl prepared
  have retired := stream_body count setup rfl c.entry.stream
  have stack : setup.regs.get .rsp = s.regs.get .rsp - 120#64 := by
    have state := stream_setup_effect (Crypto.HMACSHA256.X86_64.enteredFrame .entry s)
      ((Crypto.HMACSHA256.X86_64.entered_frame_live _ _).trans c.entry.live)
    change setup = _ at state
    rw [state]
    simp (config := {decide := true}) [installedArgs, Regs.get_set_ne,
      Crypto.HMACSHA256.X86_64.entered_frame_stack, Crypto.HMACSHA256.X86_64.HmacRoutine.locals, BitVec.sub_sub]
  have epilogue := exit_data done
    (Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp retired.live))
    (s.regs.get .rsp) (retired.stack.trans stack) c.readFrame c.link
  unfold xorPath
  simp only [List.append_assoc, observations_append, prologue_effect _ c.entry.live]
  change permittedData authority
    (observations xorEnter s ++ (observations (chunksPath count setup) setup ++
      observations xorReturn (execute (chunksPath count setup) setup)))
  rw [body.executes, data_append, data_append]
  exact ⟨entry_data s c.entry.live c.writeFrame,
    chunks_data count setup c.entry.stream c.stream rfl prepared, epilogue⟩

theorem observation_count (code : List Instr) (s : Cpu) : (observations code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih => simpa only [observations, List.length_cons] using congrArg (· + 1) (ih (step i s))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5800000 in
private theorem scheduled_xor {base : Val} (c : XorInvocation base) (env : c.Environment) :
    ∃ out, ScheduledLinkedExecution base c.authority env 0 c.cpu (observations (xorPath c.cpu) c.cpu) out ∧
      NativeXorResult c out ∧
      ∀ e ∈ observations (xorPath c.cpu) c.cpu, CallAccess (xorScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have path := xor_path c.cpu c.entry c.pc
  have value := xor_serial c.cpu c.entry
  have data := xor_data c.replayResources
  have replay := path.replay c.code value.live
    (fun e member => ⟨path.fetch_grants c.execImage e member, data e member⟩) c.image_readonly
  obtain ⟨final, native, agreement⟩ := replay.schedule env c.scopeRights 0 c.cpu.mem
    (KeepsBorrowed.refl (xorScope base c.cpu) c.cpu.mem.read) value.live
  obtain ⟨platform, registers⟩ := replay.context
  refine ⟨_, native, ⟨?_, value.returns, value.stack, value.live, value.saves, platform, registers, ?_⟩,
    replay.borrowed_accesses c.scopeRights⟩
  · rw [value.reference]
    apply congrArg Except.ok
    unfold buffer
    apply congrArg ByteArray.mk
    apply congrArg Vector.toArray
    apply Vector.ext
    intro i hi
    have onTarget := caller_region_contains_offset _ c.outputExtent i hi
    have agree := agreement _ (.inr (.inl onTarget))
    change final.read (c.cpu.regs.get .r8 + BitVec.ofNat 64 i) =
      (runXor c.cpu).mem.read (c.cpu.regs.get .r8 + BitVec.ofNat 64 i) at agree
    simp only [readBytes, Vector.getElem_ofFn, byteView_read, agree]
  · intro p held
    have readonly : ¬c.authority.writable p := fun h => c.separated p (c.scopeRights.write p h) held
    exact (agreement p (.inl held)).trans (replay.keeps_unwritable p readonly)

def xorSpecification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := XorInvocation
  Environment := XorInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => xorScope base c.cpu
  accesses := fun e => [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess := fun env => env.event
  permittedEnvironment := fun env => env.permitted
  result := NativeXorResult
  stepBound := fun c => 24 + (blockPath.length + 399) * ((streamLength (streamSetup c.cpu) + 63) / 64)
  scheduled := fun {base} c env events out => ScheduledLinkedExecution base c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    ScheduledLinkedExecution base c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SameXorInputs a.cpu b.cpu

namespace chacha20_xor_body

def requirements : Stateless.Requirements := xorSpecification.requirements

set_option maxRecDepth 8192 in
theorem equal : Stateless.Equal requirements := by
  refine xorSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out, run, result, permitted⟩ := scheduled_xor c env
    refine ⟨out, _, run, (observation_count _ _).le.trans (xor_path_bound c.cpu), result, ?_⟩
    intro e member access listed
    exact (List.mem_singleton.mp listed).symm ▸ permitted e member
  · intro base a b envA envB same profile
    obtain ⟨outA, runA, _, _⟩ := scheduled_xor a envA
    obtain ⟨outB, runB, _, _⟩ := scheduled_xor b envB
    have eq := xor_public_trace same a.entry b.entry a.pc
    rw [← eq] at runB
    exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
  · intro base c env profile events out cost execution
    exact execution.1

end chacha20_xor_body
end Crypto.ChaCha20.X86_64
