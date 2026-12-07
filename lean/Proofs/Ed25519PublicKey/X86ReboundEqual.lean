import Proofs.Ed25519PublicKey.X86ReboundComplete
import Proofs.Ed25519PublicKey.X86ReboundScheduling
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Ed25519.PublicKey (reference)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def coreAuthority (windows : Bool) (base : Val) (s : Cpu) : Authority :=
  let scope := publicKeyScope windows base s
  ⟨scope.protected, scope.exclusive, scope.protected⟩

structure Invocation (base : Val) where
  windows : Bool
  cpu : Cpu
  seed : Vector UInt8 32
  expand : CallerExpandMemory windows base (coreAuthority windows base cpu) cpu
  sha : RootSHAResources windows base (coreAuthority windows base cpu) cpu
  late : LateResources windows base (coreAuthority windows base cpu) cpu
  returnData : RootReturnResources (coreAuthority windows base cpu) cpu
  pointTarget : canonical (base + 2640#64) = true
  bytes : ∀ i : Fin 32, cpu.mem.read (cpu.regs.get .rdi + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec

def Invocation.env {base : Val} (call : Invocation base) :=
  Environment (publicKeyScope call.windows base call.cpu)

structure Invocation.PubliclyAgrees {base : Val} (a b : Invocation base) : Prop where
  profile : a.windows = b.windows
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  seed : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi
  output : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi
  returnAddress : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

structure Result {base : Val} (call : Invocation base) (out : Cpu) : Prop where
  value : fieldAt out (call.cpu.regs.get .rsi) = reference call.seed
  abi : PublicKeyABI call.cpu out
  platform : platformState out = platformState call.cpu
  shared : ∀ p, (publicKeyScope call.windows base call.cpu).shared p → out.mem.read p = call.cpu.mem.read p

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.env
  Profile := fun _ => Unit
  scope := fun {base} call => publicKeyScope call.windows base call.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => 80000000
  scheduled := fun {base} call env events out => Schedule call.windows base (coreAuthority call.windows base call.cpu) env 0 call.cpu events out
  costed := fun {base} call env _ events out cost =>
    Schedule call.windows base (coreAuthority call.windows base call.cpu) env 0 call.cpu events out ∧ cost = events.length
  samePublic := Invocation.PubliclyAgrees

private theorem coreText {base} (call : Invocation base) (routine : LinkedRoutine) (j : Nat)
    (fit : j < (routineExtent (x86Profile call.windows) routine).2) :
    (publicKeyScope call.windows base call.cpu).protected (imageBase call.windows base routine + BitVec.ofNat 64 j) := by
  apply Or.inl
  apply Or.inl
  exact ⟨routine, caller_region_contains_offset _ (call.late.geometry.textExtent routine) j fit⟩

private theorem sameAuthority {base} {a b : Invocation base} (p : a.PubliclyAgrees b) :
    coreAuthority a.windows base a.cpu = coreAuthority b.windows base b.cpu := by
  unfold coreAuthority publicKeyScope
  rw [p.profile, p.stack, p.seed, p.output]

private theorem preservedOutput {base} (a : Invocation base) (s : Cpu) (m : Mem)
    (holds : KeepsBorrowed (publicKeyScope a.windows base a.cpu) s.mem.read m.read) :
    fieldAt {s with mem := m} (a.cpu.regs.get .rsi) = fieldAt s (a.cpu.regs.get .rsi) := by
  apply fieldAt_agrees
  intro i
  let p := a.cpu.regs.get .rsi + BitVec.ofNat 64 i.val
  have inOutput : (outputRegion (a.cpu.regs.get .rsi)).Contains p :=
    caller_region_contains_offset _ a.late.geometry.outputValid i.val i.isLt
  have word := holds p (.inr (.inr inOutput))
  exact congrArg (fun b : BitVec 8 => some (none, b)) word

private theorem transfer {base} (a : Invocation base) (env : a.env) {serial events}
    (trace : Replay a.windows base (coreAuthority a.windows base a.cpu) a.cpu events serial)
    (value : ReboundResult a.cpu serial a.seed) :
    ∃ out, Schedule a.windows base (coreAuthority a.windows base a.cpu) env 0 a.cpu events out ∧ Result a out := by
  obtain ⟨m, running, kept⟩ := trace.scheduled a.late.rights (coreText a) env 0 a.cpu.mem (fun _ _ => rfl)
  let out := {serial with mem := m}
  have preserved : ∀ p, (publicKeyScope a.windows base a.cpu).shared p → out.mem.read p = a.cpu.mem.read p := by
    intro p h
    exact (kept p (.inl h)).trans (trace.keepsReadOnly p (fun w => a.late.geometry.separates p h w))
  exact ⟨out, running, (preservedOutput a serial m kept).trans value.output, ⟨value.abi.rsp, value.abi.link, value.abi.regs, value.abi.status, value.abi.live⟩, trace.platform, preserved⟩

private theorem complete : specification.Complete := by
  intro base call env
  have expanded := reboundRootExpand call.expand call.sha call.late.geometry call.late.rights call.bytes
  obtain ⟨events, _, _, ran, _, value, _, cost⟩ := reboundPublicKey_matched call.expand call.expand expanded expanded
    call.late call.late call.returnData call.returnData rfl rfl rfl call.pointTarget
  obtain ⟨out, scheduled, data⟩ := transfer call env ran value
  refine ⟨out, events, scheduled, cost, data, ?_⟩
  intro event held acc accepted
  exact (List.mem_singleton.mp accepted).symm ▸ ran.borrowed call.late.rights event held

private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  have authoritySame := sameAuthority same
  cases a with | mk wa s seedS expandS shaS lateS backS addrS bytesS =>
    cases b with | mk wb t seedT expandT shaT lateT backT addrT bytesT =>
      have e : wa = wb := same.profile
      subst wb
      have adS := reboundRootExpand expandS shaS lateS.geometry lateS.rights bytesS
      have adT := reboundRootExpand expandT shaT lateT.geometry lateT.rights bytesT
      have adT' : ExpandAdmission wa base (coreAuthority wa base s) (publicExpandEntry t) seedT := authoritySame.symm ▸ adT
      obtain ⟨events, _, _, first, second, rs, rt, _⟩ := reboundPublicKey_matched expandS (authoritySame.symm ▸ expandT)
        adS adT' lateS (authoritySame.symm ▸ lateT) backS (authoritySame.symm ▸ backT) same.stack same.seed same.output addrS
      obtain ⟨outS, runS, _⟩ := transfer ⟨wa, s, seedS, expandS, shaS, lateS, backS, addrS, bytesS⟩ envA first rs
      obtain ⟨outT, runT, _⟩ := transfer ⟨wa, t, seedT, expandT, shaT, lateT, backT, addrT, bytesT⟩ envB (authoritySame ▸ second) rt
      exact ⟨outS, outT, events, events.length, ⟨runS, rfl⟩, ⟨runT, rfl⟩⟩

namespace ed25519_public_key
def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun proof => proof.1)
end ed25519_public_key

end Crypto.Ed25519.PublicKey.X86_64.Rebound
