import Proofs.BlsFpSqrt.X86StandardPowered
namespace Crypto.BlsFpSqrt.X86_64.Standard
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (lea_word_effect)

def squareEntry (fast : Bool) (base : Val) (s : Cpu) := entryState fast base 1 (execute squareArguments s)

private theorem square_kept (s : Cpu) (live : s.ms = none) (r : GPR)
    (a : r ≠ .rdi) (b : r ≠ .rsi) (c : r ≠ .rdx) :
    (execute squareArguments s).regs.get r = s.regs.get r := by
  simp only [squareArguments, execute, List.foldl_cons, List.foldl_nil]
  simp only [lea_word_effect, live]
  rw [Regs.get_set_ne _ _ _ _ c.symm, Regs.get_set_ne _ _ _ _ b.symm,
    Regs.get_set_ne _ _ _ _ a.symm]

structure ReadyToSquare {fast : Bool} {base : Val} (c : Invocation fast base) (s mid : Cpu) : Prop where
  pc : mid.rip = multiplyAt fast base
  live : mid.ms = none
  stack : mid.regs.get .rsp = c.cpu.regs.get .rsp - 160#64
  output : mid.regs.get .rdx = (squareArea c.cpu).base
  left : mid.regs.get .rdi = (candidateArea c.cpu).base
  right : mid.regs.get .rsi = (candidateArea c.cpu).base
  savedInput : mid.regs.get .rbp = s.regs.get .rbp
  savedOutput : mid.regs.get .rbx = s.regs.get .rbx
  memory : mid.mem = s.mem.writeSize .q (innerReturn c.cpu).base (base + 57#64)

theorem square_entry {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (p : Powered c s) :
    ReadyToSquare c s (squareEntry fast base s) := by
  have a := square_prepare s p.live
  have keep (r : GPR) (rdi : r ≠ .rdi) (rsi : r ≠ .rsi) (rdx : r ≠ .rdx) (sp : r ≠ .rsp) :
      (squareEntry fast base s).regs.get r = s.regs.get r :=
    (Regs.get_set_ne _ _ _ _ sp.symm).trans (square_kept s p.live r rdi rsi rdx)
  have link : innerStack (execute squareArguments s) = (innerReturn c.cpu).base := by
    rw [innerStack, a.stack, p.stack, inner_address, BitVec.sub_sub]
    rfl
  have result (r : GPR) (sp : r ≠ .rsp) : (squareEntry fast base s).regs.get r = (execute squareArguments s).regs.get r :=
    Regs.get_set_ne _ _ _ _ sp.symm
  refine ⟨rfl, a.live, ?_, ?_, ?_, ?_, keep .rbp (by decide) (by decide) (by decide) (by decide),
    keep .rbx (by decide) (by decide) (by decide) (by decide), ?_⟩
  · change innerStack (execute squareArguments s) = _
    rw [link, inner_address]
  · rw [result .rdx (by decide), a.result, p.stack, square_address]
  · rw [result .rdi (by decide), a.first, p.stack, ← candidate_address]
  · rw [result .rsi (by decide), a.second, p.stack, ← candidate_address]
  · change ((execute squareArguments s).mem.writeSize .q (innerStack (execute squareArguments s)) (returnAddress base 1)) = _
    rw [a.memory, link]
    simp [returnAddress, callAddress, siteOffset, Crypto.BlsFpSqrt.Standard.x86CallSites, BitVec.add_assoc]
end Crypto.BlsFpSqrt.X86_64.Standard
