import Proofs.BlsFpSqrt.X86StandardPaired
namespace Crypto.BlsFpSqrt.X86_64.Standard
open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

def stackScope (fast : Bool) (base : Val) (s : Cpu) : BorrowScope :=
  ⟨(scope fast base s).protected, (frame s).Contains⟩

theorem scoped_stack {fast : Bool} {base : Val} {c : Invocation fast base} {a : Authority}
    (original : ScopedAuthority (scope fast base c.cpu) a)
    (writes : ∀ p, a.writable p → (frame c.cpu).Contains p) :
    ScopedAuthority (stackScope fast base c.cpu) a :=
  ⟨fun p h => .inl (original.read p h), writes, fun p h => .inl (original.exec p h)⟩

theorem power_no_output {fast : Bool} {base : Val} (c : Invocation fast base)
    {s : Cpu} {events : List Event}
    (run : Crypto.BlsFpPow.X86_64.Standard.Native fast (powerAt fast base) (powerAuthority c) (powerEntry c) events s) :
    ∀ e ∈ events, ∀ p, (outputArea c.cpu).Contains p → ¬(ReportedAccess e.1 e.2.1 e.2.2).writes p := by
  have authority := scoped_stack (child_authority_parent c) (fun p h => child_write_in_frame c p h.2)
  intro e member p output writing
  exact c.stackOutput p ⟨(run.borrowed authority e member).2.1 p writing, output⟩

theorem square_no_output {base : Val} {c : Invocation false base} {s t : Cpu} (v : Powered c s)
    {events : List Event} (run : Crypto.BlsFpMul.X86_64.StandardCall.Replay (multiplyAt false base)
      (squareAuthority c s) (squareEntry false base s) Crypto.BlsFpMul.X86_64.StandardCall.stagedCode events t) :
    ∀ e ∈ events, ∀ p, (outputArea c.cpu).Contains p → ¬(ReportedAccess e.1 e.2.1 e.2.2).writes p := by
  have authority := scoped_stack (square_authority_parent v) (fun p h => square_child_exclusive v p h.2)
  intro e member p output writing
  exact c.stackOutput p ⟨(run.borrowed_accesses authority e member).2.1 p writing, output⟩

theorem square_adx_no_output {base : Val} {c : Invocation true base} {s t : Cpu} (v : Powered c s)
    {events : List Event} (run : Crypto.BlsFpMul.X86_64.ADX.Replay (multiplyAt true base)
      (squareADXAuthority c s) (squareEntry true base s) Crypto.BlsFpMul.X86_64.ADX.stagedCode events t) :
    ∀ e ∈ events, ∀ p, (outputArea c.cpu).Contains p → ¬(ReportedAccess e.1 e.2.1 e.2.2).writes p := by
  have authority := scoped_stack (square_adx_authority_parent v) (fun p h => square_adx_child_exclusive v p h.2)
  intro e member p output writing
  exact c.stackOutput p ⟨(run.borrowed_accesses authority e member).2.1 p writing, output⟩
end Crypto.BlsFpSqrt.X86_64.Standard
