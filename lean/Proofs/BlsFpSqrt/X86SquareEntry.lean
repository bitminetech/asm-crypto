import Proofs.BlsFpSqrt.X86Powered

namespace Crypto.BlsFpSqrt.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (lea_word_effect DataGrants)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

def squareEntry (base : Val) (s : Cpu) := entryState base 1 (execute squareSetup s)

structure SquareArgs (s out : Cpu) : Prop where
  live : out.ms = none
  pc : out.rip = s.rip + 13#64
  memory : out.mem = s.mem
  output : out.regs.get .rdi = s.regs.get .rsp + 48#64
  input : out.regs.get .rsi = s.regs.get .rsp
  right : out.regs.get .rdx = s.regs.get .rsp
  kept : ∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → out.regs.get r = s.regs.get r

theorem square_args (s : Cpu) (live : s.ms = none) : SquareArgs s (execute squareSetup s) := by
  simp only [squareSetup, execute, List.foldl_cons, List.foldl_nil]
  rw [lea_word_effect _ .rdi _ _ _ live]
  rw [lea_word_effect _ .rsi _ _ _ (by exact live)]
  rw [lea_word_effect _ .rdx _ _ _ (by exact live)]
  constructor <;> simp (config := {decide := true}) [live, Regs.get_set_ne, BitVec.add_assoc]
  intro r first second third
  rw [Regs.get_set_ne _ _ _ _ (Ne.symm third), Regs.get_set_ne _ _ _ _ (Ne.symm second),
    Regs.get_set_ne _ _ _ _ (Ne.symm first)]

structure ReadyToSquare {base : Val} (c : Invocation base) (s mid : Cpu) : Prop where
  pc : mid.rip = multiplyAt base
  live : mid.ms = none
  stack : mid.regs.get .rsp = c.cpu.regs.get .rsp - 160#64
  output : (Crypto.BlsFpMul.X86_64.resultRegion mid).base = (squareArea c.cpu).base
  left : Crypto.BlsFpMul.X86_64.leftRegion mid = candidateArea c.cpu
  right : Crypto.BlsFpMul.X86_64.rightRegion mid = candidateArea c.cpu
  savedInput : mid.regs.get .rbp = s.regs.get .rbp
  savedOutput : mid.regs.get .rbx = s.regs.get .rbx
  memory : mid.mem = s.mem.writeSize .q (innerReturn c.cpu).base (base + 54#64)

theorem square_entry {base : Val} {c : Invocation base} {s : Cpu} (p : Powered c s) :
    ReadyToSquare c s (squareEntry base s) := by
  have a := square_args s p.live
  have keep (r : GPR) (rdi : r ≠ .rdi) (rsi : r ≠ .rsi) (rdx : r ≠ .rdx) (sp : r ≠ .rsp) :
      (squareEntry base s).regs.get r = s.regs.get r :=
    (Regs.get_set_ne _ _ _ _ sp.symm).trans (a.kept r rdi rsi rdx)
  have link : innerStack (execute squareSetup s) = (innerReturn c.cpu).base := by
    rw [innerStack, a.kept .rsp (by decide) (by decide) (by decide), p.stack, inner_address, BitVec.sub_sub]
    rfl
  have result (r : GPR) (sp : r ≠ .rsp) : (squareEntry base s).regs.get r = (execute squareSetup s).regs.get r :=
    Regs.get_set_ne _ _ _ _ sp.symm
  refine ⟨rfl, a.live, ?_, ?_, ?_, ?_, keep .rbp (by decide) (by decide) (by decide) (by decide),
    keep .rbx (by decide) (by decide) (by decide) (by decide), ?_⟩
  · rw [squareEntry, (call_restores_address 1 base _).2, link, inner_address]
  · change (squareEntry base s).regs.get .rdi = _
    rw [result .rdi (by decide), a.output, p.stack, square_address]
  · unfold Crypto.BlsFpMul.X86_64.leftRegion
    rw [result .rsi (by decide), a.input, p.stack, ← candidate_address]
    rfl
  · unfold Crypto.BlsFpMul.X86_64.rightRegion
    rw [result .rdx (by decide), a.right, p.stack, ← candidate_address]
    rfl
  · change ((execute squareSetup s).mem.writeSize .q (innerStack (execute squareSetup s)) (returnAddress base 1)) = _
    rw [a.memory, link]
    have linkValue : returnAddress base 1 = base + 54#64 := by
      change base + 49#64 + 5#64 = base + 54#64
      rw [BitVec.add_assoc]
      rfl
    rw [linkValue]

theorem square_setup_replay {base : Val} {c : Invocation base} {s : Cpu} (p : Powered c s)
    (code : Crypto.X86_64.FieldReplay.loaded x86Instructions base s) :
    ∃ events, WrapperReplay base c.authority s events (squareEntry base s) := by
  have data : DataGrants c.authority squareSetup s :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have site : s.rip = base + BitVec.ofNat 64 36 := p.pc
  have a := square_args s p.live
  obtain ⟨events, first⟩ := replay_fragment spans_checked.2.1 site code (c.codeRights .sqrt) data a.live
  have atCall : (execute squareSetup s).rip = callAddress base 1 := by
    rw [a.pc, p.pc, BitVec.add_assoc]
    rfl
  have stack : (execute squareSetup s).regs.get .rsp = c.cpu.regs.get .rsp - 152#64 :=
    (a.kept .rsp (by decide) (by decide) (by decide)).trans p.stack
  exact ⟨_, first.append (call_replay c 1 atCall a.live c.canonicalMultiply
    (first.keeps_code (c.codeRights .sqrt) code) stack)⟩

end Crypto.BlsFpSqrt.X86_64
