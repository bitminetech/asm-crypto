import Proofs.BlsFp2MulStandard.X86Trace
import Proofs.HMACSHA256.BorrowedNative
import Proofs.BlsFp2MulStandard.X86Clipped

namespace Crypto.BlsFp2MulStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event byteView ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.AES128CTR.X86_64 (observations)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp2Mul (coeffs read_field_agree coefficientAddress coeff_inside coeff_valid)

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
attribute [local irreducible] complete

def Resources.Environment {sha : Bool} {base : Val} (c : Resources sha base) := Crypto.X86_64.Environment (parameters sha c.cpu)

private theorem observe_length (ops : List Instr) (s : Cpu) :
    (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [observations, List.length_cons, ih]

private theorem base_observe_length (ops : List Instr) (s : Cpu) :
    (Crypto.BlsFpMul.X86_64.StandardCall.observe ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [Crypto.BlsFpMul.X86_64.StandardCall.observe, List.length_cons, ih]

private theorem adx_observe_length (ops : List Instr) (s : Cpu) :
    (Crypto.BlsFpMul.X86_64.ADX.observe ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [Crypto.BlsFpMul.X86_64.ADX.observe, List.length_cons, ih]

private theorem leaf_length {sha : Bool} {op : Operation} {start curr : Cpu} {auth : Authority} {e : List Event}
    (h : LeafObservation sha op start auth curr e) : e.length = (leafCode sha op).length := by
  cases op
  · unfold LeafObservation at h
    exact h.event_count
  · unfold LeafObservation at h
    exact h.event_count
  · cases sha
    · obtain ⟨_, rfl⟩ := h
      exact base_observe_length _ _
    · obtain ⟨_, rfl⟩ := h
      exact adx_observe_length _ _

def siteCount (sha : Bool) (site : Site) := (arguments site).length + 1 + (leafCode sha site.op).length

def traceCount (sha : Bool) : Nat := capture.length + siteCount sha .leftSum + siteCount sha .rightSum +
  siteCount sha .cross + siteCount sha .low + siteCount sha .high + siteCount sha .crossMinusLow +
  siteCount sha .imaginary + siteCount sha .real + finish.length

private theorem site_length {sha : Bool} {site : Site} {s t : Cpu} {auth : Authority} {e : List Event}
    (obs : SiteObservation sha site s t auth e) : e.length = siteCount sha site := by
  obtain ⟨tail, replay, rfl⟩ := obs
  simp only [siteCount, List.length_append, siteHead, observe_length, List.length_singleton,
    leaf_length replay]

theorem call_length {sha : Bool} {s : Cpu} {auth : Authority} {e : List Event} (obs : CallObservation sha s auth e) :
    e.length = traceCount sha := by
  obtain ⟨body, replay, rfl⟩ := obs
  obtain ⟨a, b, d, e, f, g, h, i, a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := replay.proof
  simp only [traceCount, List.length_append, observe_length, site_length a0, site_length a1,
    site_length a2, site_length a3, site_length a4, site_length a5, site_length a6, site_length a7]

private theorem cells_agree {m n : Mem} {scope : BorrowScope}
    (h : KeepsBorrowed scope m.read n.read) (p : Val) (held : scope.protected p) :
    (byteView n).cells p = (byteView m).cells p := by
  simp only [byteView, Arm64.Memory.ofFn, h p held]

private theorem transport {sha : Bool} {base : Val} (c : Invocation sha base) {out : Cpu} {m : Mem}
    (bare : NativeResult c.toResources out) (agree : KeepsBorrowed (parameters sha c.cpu) out.mem.read m.read) :
    NativeResult c.toResources {out with mem := m} := by
  have data (i : Fin 2) :
      BlsFpNeg.ARM64.readWords (byteView m) (coefficientAddress (layout c.cpu).destination i) =
      BlsFpNeg.ARM64.readWords (byteView out.mem) (coefficientAddress (layout c.cpu).destination i) := by
    apply read_field_agree _ (coeff_valid _ c.outputValid i)
    intro p h
    exact cells_agree agree p (.inr (.inl (coeff_inside _ c.outputValid i p h)))
  have first : BlsFpNeg.ARM64.readWords (byteView m) (layout c.cpu).destination =
      BlsFpNeg.ARM64.readWords (byteView out.mem) (layout c.cpu).destination := by
    simpa [coefficientAddress] using data 0
  have value : coeffs (byteView m) (layout c.cpu).destination = coeffs (byteView out.mem) (layout c.cpu).destination :=
    congrArg₂ Coefficients.mk first (data 1)
  exact ⟨(congrArg Coefficients.values value).trans bare.value, bare.status, bare.returns, bare.stack, bare.live,
    bare.saved, bare.platform, fun p held outside => (cells_agree agree p held).trans (bare.memory p held outside)⟩

def Executed {sha : Bool} {base : Val} (c : Resources sha base) (env : c.Environment)
    (events : List Event) (out : Cpu) : Prop :=
  LinkedSchedule (family sha c.cpu.rip) c.authority env 0 c.cpu events out ∧
    ∃ serial, Path sha c.cpu c.authority c.cpu events serial ∧
      ∀ p, ¬(parameters sha c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p

private theorem complete_call {sha : Bool} {base : Val} (c : Resources sha base) (env : c.Environment) :
    ∃ events out, Executed c env events out ∧
      NativeResult c out ∧ CallObservation sha c.cpu (clipped c).authority events ∧
      ∀ e ∈ events, CallAccess (parameters sha c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  let localCall := clipped c
  obtain ⟨events, path, result, observed⟩ := full_execution localCall
  obtain ⟨mem, scheduled, agree⟩ :=
    path.scheduled env localCall.scopeAuthority (image_borrowed c) 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  change LinkedSchedule (family sha c.cpu.rip) localCall.authority env 0
    {c.cpu with mem := c.cpu.mem} events _ at scheduled
  rw [start] at scheduled
  have callResult := transport localCall result agree
  refine ⟨events, _, ⟨widen (clipped_subset c) scheduled,
    _, widen_serial (clipped_subset c) path, ?_⟩, ?_, observed, path.borrowed_accesses localCall.scopeAuthority⟩
  · intro p away
    exact path.keeps_unwritable p (fun write => away (localCall.scopeAuthority.write p write))
  · exact ⟨callResult.value, callResult.status, callResult.returns, callResult.stack, callResult.live,
      callResult.saved, callResult.platform, callResult.memory⟩

def specification (sha : Bool) : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Resources sha
  Environment := Resources.Environment
  Profile := fun _ => Unit
  scope := fun {_base} c => parameters sha c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := NativeResult
  stepBound := fun _ => traceCount sha
  scheduled := Executed
  costed := fun c env _ events out cost => Executed c env events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

private theorem complete_execution (sha : Bool) : (specification sha).Complete := by
  intro base c env
  obtain ⟨events, out, scheduled, result, observed, rights⟩ := complete_call c env
  refine ⟨out, events, scheduled, (call_length observed).le, result, ?_⟩
  intro e he a ha
  rw [List.mem_singleton.mp ha]
  exact rights e he

private theorem timing (sha : Bool) : (specification sha).Timing := by
  intro base a b envA envB same _
  obtain ⟨e, outA, sa, _, ea, _⟩ := complete_call a envA
  obtain ⟨f, outB, sb, _, eb, _⟩ := complete_call b envB
  have shared : SamePublic (clipped a).cpu (clipped b).cpu := by
    change SamePublic a.cpu b.cpu at same
    exact ⟨same.pc, same.sp, same.dst, same.right, same.input, same.link⟩
  rw [← public_trace (clipped a) (clipped b) shared ea eb] at sb
  exact ⟨outA, outB, e, e.length, ⟨sa, rfl⟩, ⟨sb, rfl⟩⟩

namespace bls_fp2_mul

def requirements (sha : Bool) : Stateless.Requirements := (specification sha).requirements

theorem equal (sha : Bool) : Stateless.Equal (requirements sha) :=
  (specification sha).equal (complete_execution sha) (timing sha) (fun _ => ()) (fun h => h.1)

theorem baseline : Stateless.Equal (requirements false) := equal false

theorem accelerated : Stateless.Equal (requirements true) := equal true

#print axioms baseline
#print axioms accelerated

end bls_fp2_mul
end Crypto.BlsFp2MulStandard.X86_64
