import Proofs.BlsFp2Square.X86Trace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp2Square.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event byteView ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.AES128CTR.X86_64 (observations)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp2Mul (coeffs read_field_agree coefficientAddress coeff_inside coeff_valid)

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
attribute [local irreducible] complete

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (parameters c.cpu)

private theorem observe_length (ops : List Instr) (s : Cpu) :
    (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [observations, List.length_cons, ih]

private theorem mul_observe_length (ops : List Instr) (s : Cpu) :
    (Crypto.BlsFpMul.X86_64.observe ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [Crypto.BlsFpMul.X86_64.observe, List.length_cons, ih]

private theorem leaf_length {op : Operation} {start curr : Cpu} {auth : Authority} {e : List Event}
    (h : LeafObservation op start auth curr e) : e.length = (leafCode op).length := by
  cases op
  · unfold LeafObservation at h
    exact h.event_count
  · unfold LeafObservation at h
    exact h.event_count
  · rw [h.2]
    exact mul_observe_length _ _

def siteCount (site : Site) := (arguments site).length + 1 + (leafCode site.op).length

def traceCount : Nat := capture.length + siteCount .sum + siteCount .difference + siteCount .cross +
  siteCount .real + siteCount .imaginary + (returnCode 200#64 7).length

private theorem site_length {site : Site} {s t : Cpu} {auth : Authority} {e : List Event}
    (obs : SiteObservation site s t auth e) : e.length = siteCount site := by
  obtain ⟨tail, replay, rfl⟩ := obs
  simp only [siteCount, List.length_append, siteHead, observe_length, List.length_singleton,
    leaf_length replay]

theorem call_length {s : Cpu} {auth : Authority} {e : List Event} (obs : CallObservation s auth e) :
    e.length = traceCount := by
  obtain ⟨body, replay, rfl⟩ := obs
  obtain ⟨a, b, d, e, f, sum, diff, cross, real, imag, rfl⟩ := replay.proof
  simp only [traceCount, List.length_append, observe_length, site_length sum, site_length diff,
    site_length cross, site_length real, site_length imag]

private theorem cells_agree {m n : Mem} {scope : BorrowScope}
    (h : KeepsBorrowed scope m.read n.read) (p : Val) (held : scope.protected p) :
    (byteView n).cells p = (byteView m).cells p := by
  simp only [byteView, Arm64.Memory.ofFn, h p held]

private theorem transport {base : Val} (c : Invocation base) {out : Cpu} {m : Mem}
    (bare : NativeResult c out) (agree : KeepsBorrowed (parameters c.cpu) out.mem.read m.read) :
    NativeResult c {out with mem := m} := by
  have v := layout_valid c
  have data (i : Fin 2) :
      BlsFpNeg.ARM64.readWords (byteView m) (coefficientAddress (layout c.cpu).output i) =
      BlsFpNeg.ARM64.readWords (byteView out.mem) (coefficientAddress (layout c.cpu).output i) := by
    apply read_field_agree _ (coeff_valid _ v.output i)
    intro p h
    exact cells_agree agree p (.inr (.inl (coeff_inside _ v.output i p h)))
  have first : BlsFpNeg.ARM64.readWords (byteView m) (layout c.cpu).output =
      BlsFpNeg.ARM64.readWords (byteView out.mem) (layout c.cpu).output := by
    simpa [coefficientAddress] using data 0
  have value : coeffs (byteView m) (layout c.cpu).output = coeffs (byteView out.mem) (layout c.cpu).output :=
    congrArg₂ Coefficients.mk first (data 1)
  exact ⟨(congrArg Coefficients.values value).trans bare.value, bare.returns, bare.stack, bare.live,
    bare.saved, bare.platform, fun p held outside => (cells_agree agree p held).trans (bare.memory p held outside)⟩

private theorem complete_call {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ events out, ScheduledPath c.cpu c.authority env 0 c.cpu events out ∧
      NativeResult c out ∧ CallObservation c.cpu c.authority events ∧
      ∀ e ∈ events, CallAccess (parameters c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨events, path, result, observed⟩ := full_execution c
  obtain ⟨mem, scheduled, agree⟩ :=
    path.scheduled env c.scopeAuthority (image_borrowed c) 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [start] at scheduled
  exact ⟨events, _, scheduled, transport c result agree, observed, path.rights c.scopeAuthority⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {_base} c => parameters c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := NativeResult
  stepBound := fun _ => traceCount
  scheduled := fun {_base} c env events out => ScheduledPath c.cpu c.authority env 0 c.cpu events out
  costed := fun {_base} c env _ events out cost =>
    ScheduledPath c.cpu c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

private theorem complete_execution : specification.Complete := by
  intro base c env
  obtain ⟨events, out, scheduled, result, observed, rights⟩ := complete_call c env
  refine ⟨out, events, scheduled, (call_length observed).le, result, ?_⟩
  intro e he a ha
  rw [List.mem_singleton.mp ha]
  exact rights e he

private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨e, outA, sa, _, ea, _⟩ := complete_call a envA
  obtain ⟨f, outB, sb, _, eb, _⟩ := complete_call b envB
  rw [← public_trace a b same ea eb] at sb
  exact ⟨outA, outB, e, e.length, ⟨sa, rfl⟩, ⟨sb, rfl⟩⟩

namespace bls_fp2_square

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete_execution timing (fun _ => ()) (fun h => h.1)

#print axioms equal

end bls_fp2_square
end Crypto.BlsFp2Square.X86_64
