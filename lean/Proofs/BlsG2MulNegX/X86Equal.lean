import Proofs.BlsG2MulNegX.X86Serial
import Proofs.BlsG2Add.X86Trace
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2MulNegX.X86_64

variable [BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.BlsG2Double (pointValue pointRegion)
open Crypto.X86_64 (Environment Event byteView ReportedAccess platformState savedReg)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)

open Crypto.BlsG2Mul (Holds)
abbrev Call := Resources

structure Result {base : Val} (c : Call base) (out : Cpu) : Prop where
  plus : Holds (byteView out.mem) (pos c.cpu) (positive (inputPoint c.cpu))
  minus : Holds (byteView out.mem) (neg c.cpu) (negative (inputPoint c.cpu))
  projective : BlsG2Double.onCurve (inputPoint c.cpu) →
    agrees (inputPoint c.cpu) (BlsG2Double.decode (BlsG2Double.readPoint (byteView out.mem) (pos c.cpu)))
      (BlsG2Double.decode (BlsG2Double.readPoint (byteView out.mem) (neg c.cpu)))
  pc : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp+8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  status : out.regs.get .rax = 0#64
  live : out.ms = none
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
    out.mem.read p = c.cpu.mem.read p

theorem all_code_held {base : Val} (c : Invocation base) : ImageBorrow c.cpu (scopeAt base c.cpu) :=
  ⟨fun r i hi => .inl (.inl ⟨r,Crypto.ARM64.Imported.caller_region_contains_offset _ (c.codeExtent r) i hi⟩)⟩

private theorem schedule {base : Val} (c : Invocation base) (env : Environment (scopeAt base c.cpu))
    {out : Cpu} {events : List Event} (path : Path c.cpu c.authority c.cpu events out)
    (serial : CallResult c out) :
    ∃ final, ScheduledPath c.cpu c.authority env 0 c.cpu events final ∧ Result c.toResources final ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨mem,walk,data⟩ :=
    path.scheduled env c.scopeAuthority (all_code_held c) 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [start] at walk
  have plus := serial.plus.preserve (n := byteView mem) (c.destValid .pos) (by
    intro p hit
    have eq := data p (.inr ⟨.pos,hit⟩)
    simp only [byteView,Arm64.Memory.ofFn,eq])
  have minus := serial.minus.preserve (n := byteView mem) (c.destValid .neg) (by
    intro p hit
    have eq := data p (.inr ⟨.neg,hit⟩)
    simp only [byteView,Arm64.Memory.ofFn,eq])
  refine ⟨_,walk,⟨plus,minus,fun h => signed_result h plus minus,serial.pc,serial.stack,
    serial.saved,serial.status,serial.live,path.platform,?_⟩, path.rights c.scopeAuthority⟩
  intro p held away
  exact (data p held).trans (serial.outside p away)

open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)
private theorem weaken_neg {a b : Authority} (h : Subset a b) {base : Val}
    {s t : Cpu} {events : List Event} (p : BlsG2Neg.X86_64.LinkedReplay base a s events t) :
    BlsG2Neg.X86_64.LinkedReplay base b s events t := by
  induction p with
  | nil => exact .nil _
  | step live fetched form seen access _ ih => exact .step live fetched form seen (permits_weaken h access) ih

private theorem weaken_neg_scheduled {a b : Authority} (h : Subset a b) {base : Val}
    {s t : Cpu} {events : List Event} {scope : BorrowScope} {env : Environment scope} {tick : Nat}
    (p : BlsG2Neg.X86_64.LinkedSchedule base a env tick s events t) :
    BlsG2Neg.X86_64.LinkedSchedule base b env tick s events t := by
  induction p with
  | nil => exact .nil _ _
  | step live fetched form seen access _ ih => exact .step live fetched form seen (permits_weaken h access) ih


theorem Path.weaken {start s out : Cpu} {events : List Event} {a b : Authority}
    (h : Subset a b) (path : Path start a s events out) : Path start b s events out := by
  induction path with
  | nil => exact .nil _
  | localSegment p _ ih => exact .localSegment (BlsG2Double.X86_64.weaken_replay h p) ih
  | childSegment p _ ih => exact .childSegment (p.weaken h) ih
  | negSegment p _ ih => exact .negSegment (weaken_neg h p) ih

theorem ScheduledPath.weaken {start s out : Cpu} {tick : Nat} {events : List Event} {a b : Authority}
    {scope : BorrowScope} {env : Environment scope} (h : Subset a b)
    (path : ScheduledPath start a env tick s events out) : ScheduledPath start b env tick s events out := by
  induction path with
  | nil => exact .nil _ _
  | localSegment p _ ih => exact .localSegment (BlsG2Double.X86_64.weaken_schedule h p) ih
  | childSegment p _ ih => exact .childSegment (p.weaken h) ih
  | negSegment p _ ih => exact .negSegment (weaken_neg_scheduled h p) ih

def SerialFrame {base : Val} (c : Call base) (events : List Event) : Prop :=
  ∃ final, Path c.cpu c.authority c.cpu events final ∧ CallResult (clip c) final

def Executed {base : Val} (c : Call base) (env : Environment (scopeAt base c.cpu))
    (events : List Event) (out : Cpu) : Prop :=
  ScheduledPath c.cpu c.authority env 0 c.cpu events out ∧ SerialFrame c events

private theorem execute {base : Val} (c : Call base) (env : Environment (scopeAt base c.cpu)) :
    ∃ out events serialOut, Executed c env events out ∧ Result c out ∧ CallRoute (clip c) serialOut events ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨finished, events, path, transcript, serialResult⟩ := native_call (clip c)
  obtain ⟨out, walk, result, rights⟩ := schedule (clip c) env path serialResult
  exact ⟨out, events, finished,
    ⟨walk.weaken (clip_subset c), finished, path.weaken (clip_subset c), serialResult⟩,
    ⟨result.plus,result.minus,result.projective, result.pc, result.stack, result.saved, result.status, result.live,
      result.platform, result.frame⟩, transcript, rights⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call
  Environment := fun {base} c => Environment (scopeAt base c.cpu)
  Profile := fun _ => Unit
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => stepsBound
  scheduled := Executed
  costed := fun c env _ events out cost => Executed c env events out ∧ cost = events.length
  samePublic a b := Same a.cpu b.cpu

namespace bls_g2_mul_neg_x
def profileRequirements : Stateless.Requirements := specification.requirements

theorem profileEqual : Stateless.Equal profileRequirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨out, events, _, walk, result, trace, rights⟩ := execute c env
    exact ⟨out, events, walk, call_count trace, result,
      fun e member a hit => (List.mem_singleton.mp hit).symm ▸ rights e member⟩
  · intro base a b envA envB same _
    obtain ⟨outA, e, _, pathA, _, ta, _⟩ := execute a envA
    obtain ⟨outB, f, _, pathB, _, tb, _⟩ := execute b envB
    rw [← call_events ta tb same] at pathB
    exact ⟨outA, outB, e, e.length, ⟨pathA, rfl⟩, ⟨pathB, rfl⟩⟩

def requirements : Stateless.Requirements := @profileRequirements ⟨false⟩

omit [BlsG2Double.X86_64.FeatureProfile] in
theorem equal : Stateless.Equal requirements := @profileEqual ⟨false⟩

#print axioms equal

end bls_g2_mul_neg_x

namespace ADX.bls_g2_mul_neg_x

def requirements : Stateless.Requirements := @X86_64.bls_g2_mul_neg_x.profileRequirements ⟨true⟩

omit [BlsG2Double.X86_64.FeatureProfile] in
theorem equal : Stateless.Equal requirements := @X86_64.bls_g2_mul_neg_x.profileEqual ⟨true⟩

#print axioms equal

end ADX.bls_g2_mul_neg_x
end Crypto.BlsG2MulNegX.X86_64
