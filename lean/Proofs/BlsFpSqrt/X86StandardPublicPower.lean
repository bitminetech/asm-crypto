import Proofs.BlsFpSqrt.X86StandardPublicEntry
import Proofs.BlsFpPow.X86StandardEqual
import Proofs.BlsFpPow.X86ADXEqual
namespace Crypto.BlsFpSqrt.X86_64.Standard
set_option maxRecDepth 16000
open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X25519.Mul.X86_64 (publicEvents)

def powerBound : Nat := 500000

structure AfterPower {fast : Bool} {base : Val} (c : Invocation fast base) (s : Cpu) (events : List Event) : Prop where
  path : Native c c.cpu events s
  value : Powered c s

theorem prelude_exact {fast : Bool} {base : Val} (c : Invocation fast base) :
    WrapperReplay fast base c.authority c.cpu
      (publicEvents entry c.cpu ++ [callEvents fast 0 (entered c.cpu)]) (powerEntry c) := by
  have start : c.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have ready := prepare c.cpu c.active
  have site : (entered c.cpu).rip = callAddress base 0 := by rw [ready.pc, c.pc]; rfl
  have first := replay_fragment_events (spans_checked fast).1 start (c.loaded .sqrt) (c.codeRights .sqrt) (entry_grants c) ready.live
  exact first.append (call_replay c 0 site ready.live c.canonicalPower
    (first.keeps_code (c.codeRights .sqrt) (c.loaded .sqrt)) ready.stack)

theorem front_public {fast : Bool} {base : Val} {c d : Invocation fast base} (same : SamePublic c d) :
    publicEvents entry c.cpu ++ [callEvents fast 0 (entered c.cpu)] =
      publicEvents entry d.cpu ++ [callEvents fast 0 (entered d.cpu)] := by
  have a := prepare c.cpu c.active
  have b := prepare d.cpu d.active
  have pc := a.pc.trans ((congrArg (· + 34#64) (c.pc.trans d.pc.symm)).trans b.pc.symm)
  have stack := a.stack.trans ((congrArg (· - 152#64) same.stack).trans b.stack.symm)
  rw [entry_public same, call_public fast 0 pc stack]

theorem power_paired {fast : Bool} {base : Val} {c d : Invocation fast base} (same : SamePublic c d) :
    ∃ s t events, events.length ≤ powerBound ∧
      Crypto.BlsFpPow.X86_64.Standard.Native fast (powerAt fast base) (powerAuthority c) (powerEntry c) events s ∧
      Crypto.BlsFpPow.X86_64.Standard.Native fast (powerAt fast base) (powerAuthority d) (powerEntry d) events t ∧
      Crypto.BlsFpPow.X86_64.Standard.Result (checkedPowerInvocation c) s ∧
      Crypto.BlsFpPow.X86_64.Standard.Result (checkedPowerInvocation d) t := by
  cases fast with
  | false => exact Crypto.BlsFpPow.X86_64.Standard.StandardCall.paired (child_public same)
  | true => exact Crypto.BlsFpPow.X86_64.Standard.ADX.paired (child_public same)

theorem powers_paired {fast : Bool} {base : Val} {c d : Invocation fast base} (same : SamePublic c d) :
    ∃ s t events, events.length ≤ 500100 ∧ AfterPower c s events ∧ AfterPower d t events := by
  let first := publicEvents entry c.cpu ++ [callEvents fast 0 (entered c.cpu)]
  have left : WrapperReplay fast base c.authority c.cpu first (powerEntry c) := prelude_exact c
  have right : WrapperReplay fast base d.authority d.cpu first (powerEntry d) := by
    unfold first
    rw [front_public same]
    exact prelude_exact d
  obtain ⟨s, t, rest, count, powS, powT, valueS, valueT⟩ := power_paired same
  refine ⟨s, t, first ++ (rest ++ []), ?_,
    ⟨.wrapper left (.power powS (.done s)), powered_value c powS valueS⟩,
    ⟨.wrapper right (.power powT (.done t)), powered_value d powT valueT⟩⟩
  have firstCount : first.length = 13 := by
    unfold first
    rw [List.length_append, Crypto.BlsFpPow.X86_64.observation_count]
    change entry.length + 1 = 13
    decide +kernel
  simp only [List.length_append, firstCount, List.length_nil, Nat.add_zero, powerBound] at *
  omega
end Crypto.BlsFpSqrt.X86_64.Standard
