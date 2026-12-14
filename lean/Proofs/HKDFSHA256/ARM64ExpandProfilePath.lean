import Proofs.HKDFSHA256.ARM64ExpandProfileGrants
import Proofs.HMACSHA256.ARM64EntryProfileTrace
import Proofs.HKDFSHA256.ARM64ExpandProfilePlatform

namespace Crypto.HKDFSHA256.ARM64

open Crypto.Baseline Crypto.ARM64.Imported Crypto.Reference
open Crypto.ARM64.CallFrame (State)
open Crypto.HMACSHA256.ARM64
open Crypto.HMACSHA256.KeyProfile (System)

set_option maxRecDepth 8192
set_option maxHeartbeats 4800000

/-- The serial path keeps the certified callees as segments, so scheduling
can replay them with their own local and SHA-256 semantics. -/
inductive ProfileExpandPath (fast : Bool) (os : System) (base : Addr)
    (authority : Authority) (scope : BorrowScope) : State → List InstructionObservation → State → Prop where
  | localSteps {s t : Arm64.State} {fpcr : BitVec 32} {trace}
      (run : ProfileExpandLocal base s trace t) (loaded : (expandProgram base).CodeLoaded s.mem) :
      ProfileExpandPath fast os base authority scope ⟨s, fpcr⟩ trace ⟨t, fpcr⟩
  | keyCall {s out : State} {prk : ByteList} {extent : Nat} {trace}
      (caller : ProfileKeyCaller fast os (expandProfileKeyBase base) s.cpu prk extent authority)
      (run : EntryKeyPath fast os (expandProfileKeyBase base) s prk extent authority trace out)
      (control : out.fpcr = s.fpcr)
      (permissions : GrantsPreserved s.cpu.mem out.cpu.mem)
      (owned : ∀ e ∈ trace, CallAccess scope (observedAccessEvent e))
      (frame : ∀ p, ¬ scope.exclusive p → out.cpu.mem.cells p = s.cpu.mem.cells p)
      (platform : FinishPlatform s.cpu out.cpu) :
      ProfileExpandPath fast os base authority scope s trace out
  | finishCall {s out bodyOut : State} {inner : ByteList} {k0 : HmacKeyBlock} {extent : Nat}
      (caller : ProfileFinishCaller fast os (expandProfileFinishBase base) s.cpu inner k0 extent authority)
      (body : ProfileFinishBody fast os (expandProfileFinishBase base)
        ⟨enteredState s.cpu 224#64, s.fpcr⟩ bodyOut inner k0)
      (witness : FinishLocalWitness fast os (expandProfileFinishBase base) s out bodyOut inner k0 body)
      (run : FinishSerialSteps fast os (expandProfileFinishBase base) s body.trace out)
      (extentEq : body.extent = extent) (authorityEq : body.authority = authority)
      (owned : ∀ e ∈ body.trace, CallAccess scope (observedAccessEvent e))
      (frame : ∀ p, ¬ scope.exclusive p → out.cpu.mem.cells p = s.cpu.mem.cells p)
      (platform : FinishPlatform s.cpu out.cpu) :
      ProfileExpandPath fast os base authority scope s body.trace out
  | append {s mid out : State} {front back}
      (a : ProfileExpandPath fast os base authority scope s front mid)
      (b : ProfileExpandPath fast os base authority scope mid back out) :
      ProfileExpandPath fast os base authority scope s (front ++ back) out

theorem ProfileExpandPath.fpcr {fast os base authority scope s out trace}
    (path : ProfileExpandPath fast os base authority scope s trace out) : out.fpcr = s.fpcr := by
  induction path with
  | localSteps => rfl
  | keyCall _ _ control _ _ _ _ => exact control
  | finishCall _ _ _ run _ _ _ _ _ => exact run.fpcr_eq
  | append _ _ e f => exact f.trans e

theorem ProfileExpandPath.platform {fast os base authority scope s out trace}
    (path : ProfileExpandPath fast os base authority scope s trace out) : FinishPlatform s.cpu out.cpu := by
  induction path with
  | localSteps run loaded => exact RoutineLocalSteps.expand_platform run loaded
  | keyCall _ _ _ _ _ _ kept => exact kept
  | finishCall _ _ _ _ _ _ _ _ kept => exact kept
  | append _ _ a b => exact b.trans a

private theorem sha_grants {fast base s out msg trace}
    (run : FinishSHAExecution fast base s out msg trace) : GrantsPreserved s.cpu.mem out.cpu.mem := by
  cases fast
  · exact run.1.grants
  · obtain ⟨_, _, steps, _⟩ := run
    exact profile_sha_grants steps

private theorem finish_grants {fast os base s out trace}
    (run : FinishSerialSteps fast os base s trace out) : GrantsPreserved s.cpu.mem out.cpu.mem := by
  induction run with
  | localSteps steps => exact steps.entry_grants
  | sha call => exact sha_grants call
  | append _ _ a b => exact a.trans b

theorem ProfileExpandPath.grants {fast os base authority scope s out trace}
    (path : ProfileExpandPath fast os base authority scope s trace out) : GrantsPreserved s.cpu.mem out.cpu.mem := by
  induction path with
  | localSteps run _ => exact run.entry_grants
  | keyCall _ _ _ perm _ _ _ => exact perm
  | finishCall _ _ _ run _ _ _ _ _ => exact finish_grants run
  | append _ _ a b => exact a.trans b

theorem ProfileExpandCaller.run_key {fast os base s b prk info length authority}
    (c : ProfileExpandCaller fast os base s b prk info length authority)
    (start : State)
    (args : start.cpu.sp = expandLocalSP s ∧ start.cpu.readReg64 .x0 = b.prk.base ∧
      start.cpu.readReg64 .x1 = (expandProfileKey s).base ∧ start.cpu.pc = expandProfileKeyBase base)
    (live : start.cpu.status = .Running)
    (encoded : Crypto.HMACSHA256.EncodedByteList start.cpu.mem b.prk.base prk)
    (grants : GrantsPreserved s.mem start.cpu.mem)
    (keyLoaded : (programAt (Crypto.HMACSHA256.KeyProfile.armKey os fast)
      (expandProfileKeyBase base)).CodeLoaded start.cpu.mem)
    (shaLoaded : (finishSHAProgram fast (expandProfileSHA fast os base)).CodeLoaded start.cpu.mem) :
    ∃ out trace, ProfileExpandPath fast os base authority (expandBorrowScope fast os base b) start trace out ∧
      ProfileSerialResult fast start out prk ∧
      EntryKeyPath fast os (expandProfileKeyBase base) start prk b.prk.bytes authority trace out ∧
      (∀ e ∈ trace, CallAccess (profileKeyScope fast os (expandProfileKeyBase base) start.cpu b.prk.bytes)
        (observedAccessEvent e)) := by
  let caller := c.keyGrant args.1 args.2.1 args.2.2.1 args.2.2.2 live encoded grants keyLoaded shaLoaded
  obtain ⟨out, trace, _, result, permissions, run, owns⟩ :=
    profile_entry_key_serial fast os (expandProfileKeyBase base) start prk b.prk.bytes authority caller
  have scope := c.keyScope args.1 args.2.1 args.2.2.1
  have stable (p : Addr) (off : ¬ (expandBorrowScope fast os base b).exclusive p) :
      out.cpu.mem.cells p = start.cpu.mem.cells p := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, frame⟩ := result
    exact frame p (fun h => off (scope.writable p (.inr h))) (fun h => off (scope.writable p (.inl h)))
  exact ⟨out, trace, .keyCall caller run result.2.2.2.2.1 permissions
    (fun e h => lift_sha_access (owns e h) scope.readable scope.writable) stable
    ⟨result.2.2.2.2.2.2.1, result.2.2.2.2.2.2.2.1, result.2.2.2.2.2.2.2.2.1, result.2.2.2.2.2.2.2.2.2.1⟩, result, run, owns⟩

theorem ProfileExpandCaller.run_finish {fast os base s b prk info length authority}
    (c : ProfileExpandCaller fast os base s b prk info length authority)
    (start : State) (inner : ByteList) (k0 : HmacKeyBlock)
    (args : start.cpu.sp = expandLocalSP s ∧ start.cpu.readReg64 .x0 = b.scratch.base + 8#64 ∧
      start.cpu.readReg64 .x1 = (expandProfileKey s).base ∧
      start.cpu.readReg64 .x2 = (expandProfileDigest s).base ∧ start.cpu.pc = expandProfileFinishBase base)
    (live : start.cpu.status = .Running) (layout : inner.WellFormed)
    (fits : inner.size ≤ b.scratch.bytes - 8) (count : inner.bytes.size < 2 ^ 61)
    (encoded : Crypto.HMACSHA256.EncodedByteList start.cpu.mem (b.scratch.base + 8#64) inner)
    (keyAt : ∀ i : Fin 64, start.cpu.mem.read8 ((expandProfileKey s).base + BitVec.ofNat 64 i.val) = k0[i.val].toBitVec)
    (grants : GrantsPreserved s.mem start.cpu.mem)
    (helperLoaded : (programAt (Crypto.HMACSHA256.FinishProfile.armFinish os fast)
      (expandProfileFinishBase base)).CodeLoaded start.cpu.mem)
    (shaLoaded : (finishSHAProgram fast (expandProfileSHA fast os base)).CodeLoaded start.cpu.mem) :
    ∃ out bodyOut, ∃ body : ProfileFinishBody fast os (expandProfileFinishBase base)
        ⟨enteredState start.cpu 224#64, start.fpcr⟩ bodyOut inner k0,
      ProfileExpandPath fast os base authority (expandBorrowScope fast os base b) start body.trace out ∧
      ProfileFinishResult start out inner k0 ∧
      (∀ p, ¬ (profileFinishWorkspace fast start.cpu).Contains p → ¬ (finishMac start.cpu).Contains p →
        out.cpu.mem.cells p = start.cpu.mem.cells p) ∧
      body.trace.length = 47 + body.innerTrace.length + body.outerTrace.length := by
  let caller := c.finishGrant args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2 live layout fits count
    encoded keyAt grants helperLoaded shaLoaded
  obtain ⟨out, bodyOut, body, ⟨witness⟩, run, result, frame, extent, auth, bound⟩ :=
    profile_finish_serial fast os (expandProfileFinishBase base) start inner k0
      (b.scratch.bytes - 8) authority caller
  have coverage := c.finishScope args.1 args.2.1 args.2.2.1 args.2.2.2.1
  have stable (p : Addr) (off : ¬ (expandBorrowScope fast os base b).exclusive p) :
      out.cpu.mem.cells p = start.cpu.mem.cells p :=
    frame p (fun h => off (coverage.writable p (.inl h))) (fun h => off (coverage.writable p (.inr h)))
  obtain ⟨_, _, alternate, _, owned, _, _, _⟩ := profile_finish_scheduled caller (entryIdentity _) 0
  have same := body.same_complete_trace alternate ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨out, bodyOut, body, .finishCall caller body witness run extent auth
    (fun e h => lift_sha_access (owned e (same ▸ h)) coverage.readable coverage.writable) stable result.platform,
    result, frame, bound⟩

end Crypto.HKDFSHA256.ARM64
