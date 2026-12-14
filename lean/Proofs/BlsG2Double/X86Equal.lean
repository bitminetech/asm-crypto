import Proofs.BlsG2Double.X86Trace
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Double.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event byteView ReportedAccess platformState savedReg)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)

abbrev Call := Resources

structure Result {base : Val} (c : Call base) (out : Cpu) : Prop where
  value : pointValue (byteView out.mem) (layout c.cpu).destination =
    reference (readPoint (byteView c.cpu.mem) (layout c.cpu).source)
  pc : out.rip = c.cpu.mem.readSize .q (linkRegion c.cpu).base
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp+8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  status : out.regs.get .rax = 0#64
  live : out.ms = none
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
    out.mem.read p = c.cpu.mem.read p

private theorem output_agrees {base : Val} (c : Invocation base) {m n : Mem}
    (cells : KeepsBorrowed (scopeAt base c.cpu) m.read n.read) :
    pointValue (byteView n) (layout c.cpu).destination = pointValue (byteView m) (layout c.cpu).destination := by
  let p := (layout c.cpu).destination
  have read (i : Fin 3) :
      (readFp2 (byteView n) (p + BitVec.ofNat 64 (96 * i.val))).values =
        (readFp2 (byteView m) (p + BitVec.ofNat 64 (96 * i.val))).values := by
    have fits : 96 * i.val + 96 ≤ (pointRegion p).bytes := by change _ ≤ 288; have := i.isLt; omega
    have valid := slice_valid _ _ _ c.outputValid fits (by decide : 0 < 96)
    apply congrArg Crypto.BlsFp2Add.Coefficients.values
    apply fp2_bytes_agree _ _ valid
    intro addr hit
    have h := cells addr (.inr (.inl (slice_inside _ _ _ c.outputValid fits (by decide) addr hit)))
    simp only [byteView, Arm64.Memory.ofFn, h]
  have zero := read 0
  change (readFp2 (byteView n) (p + 0#64)).values =
    (readFp2 (byteView m) (p + 0#64)).values at zero
  rw [BitVec.add_zero] at zero
  exact Prod.ext zero (Prod.ext (read 1) (read 2))

private theorem schedule {base : Val} (c : Invocation base) (env : Environment (scopeAt base c.cpu))
    {out : Cpu} {events : List Event} (path : Path c.cpu c.authority c.cpu events out)
    (serial : SerialResult c out) :
    ∃ final, ScheduledPath c.cpu c.authority env 0 c.cpu events final ∧ Result c.toResources final ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨mem,walk,data⟩ :=
    path.scheduled env c.scopeAuthority (all_code_held c) 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [start] at walk
  refine ⟨_,walk,⟨(output_agrees c data).trans serial.value, serial.caller.pc,serial.caller.stack,
    serial.caller.saved,serial.caller.status,serial.caller.live,path.platform,?_⟩, path.rights c.scopeAuthority⟩
  intro p held away
  exact (data p held).trans (serial.outside p (fun h => away (.inr h)) (fun h => away (.inl h)))

open Crypto.BlsFp6Mul.X86_64 (Subset)

theorem Path.weaken {start s out : Cpu} {events : List Event} {a b : Authority}
    (h : Subset a b) (path : Path start a s events out) : Path start b s events out := by
  induction path with
  | nil => exact .nil _
  | localSegment p _ ih => exact .localSegment (weaken_replay h p) ih
  | multiply pc p _ ih => exact .multiply pc (weaken_replay h p) ih
  | addition pc p _ ih => exact .addition pc (weaken_replay h p) ih
  | subtract pc p _ ih => exact .subtract pc (weaken_replay h p) ih
  | square pc p _ ih => exact .square pc (weaken_replay h p) ih

theorem ScheduledPath.weaken {start s out : Cpu} {tick : Nat} {events : List Event} {a b : Authority}
    {scope : BorrowScope} {env : Environment scope} (h : Subset a b)
    (path : ScheduledPath start a env tick s events out) : ScheduledPath start b env tick s events out := by
  induction path with
  | nil => exact .nil _ _
  | localSegment p _ ih => exact .localSegment (weaken_schedule h p) ih
  | multiply pc p _ ih => exact .multiply pc (weaken_schedule h p) ih
  | addition pc p _ ih => exact .addition pc (weaken_schedule h p) ih
  | subtract pc p _ ih => exact .subtract pc (weaken_schedule h p) ih
  | square pc p _ ih => exact .square pc (weaken_schedule h p) ih

def SerialFrame {base : Val} (c : Call base) (events : List Event) : Prop :=
  ∃ final, Path c.cpu c.authority c.cpu events final ∧ SerialResult (clip c) final

def Executed {base : Val} (c : Call base) (env : Environment (scopeAt base c.cpu))
    (events : List Event) (out : Cpu) : Prop :=
  ScheduledPath c.cpu c.authority env 0 c.cpu events out ∧ SerialFrame c events

private theorem execute {base : Val} (c : Call base) (env : Environment (scopeAt base c.cpu)) :
    ∃ out events serialOut, Executed c env events out ∧ Result c out ∧ Transcript (clip c) serialOut events ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨finished, events, path, transcript, serialResult⟩ := serial (clip c)
  obtain ⟨out, walk, result, rights⟩ := schedule (clip c) env path serialResult
  exact ⟨out, events, finished,
    ⟨walk.weaken (clip_subset c), finished, path.weaken (clip_subset c), serialResult⟩,
    ⟨result.value, result.pc, result.stack, result.saved, result.status, result.live,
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
  stepBound := fun _ => traceBound
  scheduled := Executed
  costed := fun c env _ events out cost => Executed c env events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_g2_double
def profileRequirements : Stateless.Requirements := specification.requirements

theorem profileEqual : Stateless.Equal profileRequirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨out, events, _, walk, result, trace, rights⟩ := execute c env
    exact ⟨out, events, walk, (transcript_count trace).le, result,
      fun e member a hit => (List.mem_singleton.mp hit).symm ▸ rights e member⟩
  · intro base a b envA envB same _
    obtain ⟨outA, e, _, pathA, _, ta, _⟩ := execute a envA
    obtain ⟨outB, f, _, pathB, _, tb, _⟩ := execute b envB
    rw [← transcript_public (clip a) (clip b) same ta tb] at pathB
    exact ⟨outA, outB, e, e.length, ⟨pathA, rfl⟩, ⟨pathB, rfl⟩⟩

def requirements : Stateless.Requirements := @profileRequirements ⟨false⟩

omit [FeatureProfile] in
theorem equal : Stateless.Equal requirements := @profileEqual ⟨false⟩

#print axioms equal

end bls_g2_double

namespace ADX.bls_g2_double

def requirements : Stateless.Requirements := @X86_64.bls_g2_double.profileRequirements ⟨true⟩

omit [FeatureProfile] in
theorem equal : Stateless.Equal requirements := @X86_64.bls_g2_double.profileEqual ⟨true⟩

#print axioms equal

end ADX.bls_g2_double
end Crypto.BlsG2Double.X86_64
