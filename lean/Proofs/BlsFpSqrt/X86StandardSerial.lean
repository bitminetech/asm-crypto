import Proofs.BlsFpSqrt.X86StandardLinked
namespace Crypto.BlsFpSqrt.X86_64.Standard
open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.BlsFpSqrt.X86_64 (chosen)

theorem powered_image {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (p : Powered c s) :
    Crypto.X86_64.FieldReplay.loaded (instructions fast) base s := by
  intro offset fits
  have member := Crypto.ARM64.Imported.caller_region_contains_offset _ (c.codeValid .sqrt) offset fits
  have away : ¬ (frame c.cpu).Contains (base + BitVec.ofNat 64 offset) := by
    intro stack
    exact c.exclusiveShared _ (.inl stack) (.inl ⟨.sqrt, member⟩)
  change UInt8.ofBitVec (s.mem.read (base + BitVec.ofNat 64 offset)) = _
  rw [p.unchanged _ away]
  exact c.loaded .sqrt offset fits

theorem squared_image {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (p : Squared c s) :
    Crypto.X86_64.FieldReplay.loaded (instructions fast) base s := by
  intro offset fits
  have member := Crypto.ARM64.Imported.caller_region_contains_offset _ (c.codeValid .sqrt) offset fits
  have away : ¬ (frame c.cpu).Contains (base + BitVec.ofNat 64 offset) := by
    intro stack
    exact c.exclusiveShared _ (.inl stack) (.inl ⟨.sqrt, member⟩)
  change UInt8.ofBitVec (s.mem.read (base + BitVec.ofNat 64 offset)) = _
  rw [p.unchanged _ away]
  exact c.loaded .sqrt offset fits

theorem square_native {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (p : Powered c s) :
    ∃ out events, Native c (squareEntry fast base s) events out ∧ Squared c out := by
  cases fast with
  | false =>
    obtain ⟨out, events, answer, run, result⟩ := square_run p
    have code : Crypto.BlsFpMul.X86_64.StandardCall.loaded (multiplyAt false base) (squareEntry false base s) := by
      simpa [imageInstructions, Crypto.X86_64.FieldReplay.loaded, Crypto.BlsFpMul.X86_64.StandardCall.loaded] using square_image p
    exact ⟨out, events, by simpa using Native.baseline rfl (square_authority_parent p) (by exact ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩) run (.done out), square_done p code result⟩
  | true =>
    obtain ⟨out, events, answer, run, result⟩ := square_adx_run p
    have code : Crypto.BlsFpMul.X86_64.ADX.loaded (multiplyAt true base) (squareEntry true base s) := by
      simpa [imageInstructions, Crypto.X86_64.FieldReplay.loaded, Crypto.BlsFpMul.X86_64.ADX.loaded] using square_image p
    exact ⟨out, events, by simpa using Native.accelerated rfl (square_adx_authority_parent p) (by exact ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩) run (.done out), square_adx_done p code result⟩

theorem serial {fast : Bool} {base : Val} (c : Invocation fast base) :
    ∃ out events, Native c c.cpu events out ∧ SerialResult c out := by
  obtain ⟨before, front⟩ := power_prelude c
  obtain ⟨powered, powers, powRun, powResult⟩ := actual_power c
  have p : Powered c powered := powered_value c powRun powResult
  obtain ⟨setupEvents, setup⟩ := square_setup_replay p (powered_image p)
  obtain ⟨squared, squareEvents, squareRun, sq⟩ := square_native p
  obtain ⟨decision, decided⟩ := decision_exact sq (squared_image sq)
  have ready := ready_tail sq decided
  have tail := tail_exact ready (decision.keeps_code (c.codeRights .sqrt) (squared_image sq))
  let out := finalState (chosen squared) (accepted c.cpu)
  have start : Native c c.cpu (before ++ powers) powered := by simpa using Native.wrapper front (.power powRun (.done powered))
  have call : Native c powered (setupEvents ++ squareEvents) squared := .wrapper setup squareRun
  let decisionEvents := Crypto.X25519.Mul.X86_64.publicEvents decisionProgram squared
  let tailEvents := Crypto.X25519.Mul.X86_64.publicEvents (tailProgram (accepted c.cpu)) (chosen squared)
  have last : Native c squared (decisionEvents ++ tailEvents) out := by simpa using Native.wrapper decision (.wrapper tail (.done out))
  exact ⟨out, _, start.append (call.append last), serial_result ready⟩
end Crypto.BlsFpSqrt.X86_64.Standard
