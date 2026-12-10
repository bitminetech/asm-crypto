import Proofs.BlsFpSqrt.X86StandardPrelude
namespace Crypto.BlsFpSqrt.X86_64.Standard
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)

theorem square_setup_replay {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (p : Powered c s)
    (code : Crypto.X86_64.FieldReplay.loaded (instructions fast) base s) :
    ∃ events, WrapperReplay fast base c.authority s events (squareEntry fast base s) := by
  have data : DataGrants c.authority squareArguments s :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have site : s.rip = base + BitVec.ofNat 64 39 := p.pc
  have a := square_prepare s p.live
  obtain ⟨events, first⟩ := replay_fragment (spans_checked fast).2.1 site code (c.codeRights .sqrt) data a.live
  have atCall : (execute squareArguments s).rip = callAddress base 1 := by
    rw [a.pc, p.pc, BitVec.add_assoc]
    rfl
  have stack : (execute squareArguments s).regs.get .rsp = c.cpu.regs.get .rsp - 152#64 := a.stack.trans p.stack
  exact ⟨_, first.append (call_replay c 1 atCall a.live c.canonicalMultiply
    (first.keeps_code (c.codeRights .sqrt) code) stack)⟩
end Crypto.BlsFpSqrt.X86_64.Standard
