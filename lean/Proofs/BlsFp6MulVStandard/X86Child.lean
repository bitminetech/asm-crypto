import Proofs.BlsFp6MulVStandard.X86Invocation
import Proofs.BlsFp2MulNrStandard.X86Ambient

namespace Crypto.BlsFp6MulVStandard.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFp2MulNrStandard.X86_64
  (Call Run VerifiedResult clipped scope build_run native family events)
open Crypto.X86_64 (Event platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem serial_child {sha : Bool} {base : Val} (c : Call sha base) :
    ∃ front low mid high tail, Run c front low mid high tail ∧
      LinkedReplay (family sha base) (clipped c) c.cpu (events c front low mid high tail)
        (native sha base c.cpu) ∧
      VerifiedResult c (native sha base c.cpu) ∧
      ∀ p, ¬ (scope sha base c.cpu).exclusive p →
        (native sha base c.cpu).mem.read p = c.cpu.mem.read p := by
  obtain ⟨front, low, mid, high, tail, r⟩ := build_run c
  have path := r.before_tail.append r.tail
  have outcome := r.verified_result (native sha base c.cpu).mem (fun _ _ => rfl)
  exact ⟨front, low, mid, high, tail, r, path, outcome,
    fun p h => path.keeps_unwritable p (fun wr => h wr.2)⟩

abbrev afterChild (sha : Bool) (s : Cpu) := native sha (callee sha s.rip) (child sha s)

structure ChildState (sha : Bool) (s out : Cpu) : Prop where
  live : out.ms = none
  returns : out.rip = resume s.rip
  stack : out.regs.get .rsp = temporary s
  src : out.regs.get .rbp = input s
  dst : out.regs.get .rbx = output s
  status : out.regs.get .rax = 0#64
  platform : platformState out = platformState (child sha s)
  outside : ∀ p, ¬ (fp2Frame s).Contains p → ¬ (scratch s).Contains p →
    out.mem.read p = (child sha s).mem.read p

private theorem transfer (sha : Bool) (s t : Cpu) (a : Authority) (i : AuthorityInputs sha s a)
    (c : Call sha (callee sha s.rip)) (src : c.cpu = child sha s)
    (r : VerifiedResult c t)
    (outside : ∀ p, ¬ (scope sha (callee sha s.rip) c.cpu).exclusive p → t.mem.read p = c.cpu.mem.read p) :
    ChildState sha s t := by
  have p := prepared s i.alive
  have status := r.status
  have ret := r.returns
  have sp := r.stack
  have platform := r.platform
  have rbp := r.saved 1
  have rbx := r.saved 0
  rw [src] at ret sp platform rbp rbx
  refine ⟨r.live, ret.trans (called_return sha s), ?_, ?_, ?_, status, platform, ?_⟩
  · rw [sp, child, entered, Regs.get_set_same, p.rsp, BitVec.sub_add_cancel]
  · exact rbp.trans ((called_register sha s .rbp (by decide)).trans p.savedSrc)
  · exact rbx.trans ((called_register sha s .rbx (by decide)).trans p.savedDst)
  · intro q f o
    rw [← src]
    apply outside
    intro hit
    rw [src] at hit
    rcases hit with frame | out
    · exact f (child_stack sha s p ▸ frame)
    · exact o (child_out sha s p ▸ out)

theorem child_state (sha : Bool) (s : Cpu) (a : Authority) (i : AuthorityInputs sha s a) :
    ∃ head low middle high tail,
      let c := childCall sha s a i
      Run c head low middle high tail ∧
      LinkedReplay (family sha (callee sha s.rip)) (clipped c) (child sha s)
        (events c head low middle high tail) (afterChild sha s) ∧
      VerifiedResult c (afterChild sha s) ∧ ChildState sha s (afterChild sha s) := by
  let c := childCall sha s a i
  obtain ⟨head, low, middle, high, tail, r, path, arithmetic, untouched⟩ := serial_child c
  exact ⟨head, low, middle, high, tail, r, path, arithmetic, transfer sha s _ a i c rfl arithmetic untouched⟩

#print axioms child_state

end Crypto.BlsFp6MulVStandard.X86_64
