import Proofs.KzgDomain.X86Value

set_option autoImplicit false

namespace Crypto.Kzg.Domain.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (Family LinkedSchedule)
open Crypto.KzgBitReversal (Index address)
open Crypto.KzgBitReversal.X86_64 (callScope invocationCode)

private theorem scheduled_platform {Image : Type} {code : Family Image} {authority : Authority}
    {borrow : BorrowScope} {env : Crypto.X86_64.Environment borrow} {tick : Nat} {s out : Cpu} {events : List Event}
    (run : LinkedSchedule code authority env tick s events out) : platformState out = platformState s := by
  induction run with
  | nil => rfl
  | step live _ form _ _ _ ih => exact ih.trans (code.platform form _ live)

private theorem include_access {parent child : BorrowScope} {e : AccessEvent}
    (read : ∀ p, child.protected p → parent.protected p) (write : ∀ p, child.exclusive p → parent.exclusive p)
    (rights : CallAccess child e) : CallAccess parent e :=
  ⟨fun p h => read p (rights.1 p h), fun p h => write p (rights.2.1 p h), rights.2.2.1, rights.2.2.2⟩

attribute [local irreducible] Crypto.KzgBitReversal.X86_64.invocationCode

structure Call (base : Val) where
  cpu : Cpu
  ready : Invocation base cpu

structure PublicCall {base : Val} (a b : Call base) : Prop where
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  destination : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi
  link : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

structure Result (base : Val) (s out : Cpu) : Prop where
  value : ∀ (i : Index 12) (j : Fin 32), UInt8.ofBitVec (out.mem.read (address (s.regs.get .rdi) i j)) =
    (reference[i.val]'(by rw [reference_size]; exact i.isLt))[j.val]
  link : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  platform : platformState out = platformState s
  unchanged : ∀ p, (scope base s).protected p → ¬(scope base s).exclusive p → out.mem.read p = s.mem.read p

def reversalBound : Nat := 4096 * 512 + 64

def stepBound : Nat :=
  (enterTrace 0 0).length + Crypto.Kzg.RootsOfUnity.X86_64.stepBound 4096 +
    (reversalTrace 0 0).length + reversalBound + finishCode.length

inductive Scheduled {base : Val} (c : Call base) (env : Environment c.ready) : List Event → Cpu → Prop where
  | phases {before roots prepare reverse finish : List Event} {m : Mem} {mid entry done out : Cpu}
      (first : FirstCall c.ready env before m)
      (root : RootsRun c.ready env before.length m roots mid)
      (second : SecondCall (mid := mid) c.ready env (before.length + roots.length) prepare entry)
      (bit : ReversalRun c.ready second.ready env (before.length + roots.length + prepare.length) reverse done)
      (last : FinishRun (reversed := done) c.ready env
        (before.length + roots.length + prepare.length + reverse.length) finish out) :
      Scheduled c env ((((before ++ roots) ++ prepare) ++ reverse) ++ finish) out

theorem Scheduled.safe {base : Val} {c : Call base} {env : Environment c.ready}
    {trace : List Event} {out : Cpu} (run : Scheduled c env trace out) :
    Result base c.cpu out ∧ ∀ e ∈ trace, CallAccess (scope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  cases run with
  | phases first root second bit last =>
    refine ⟨⟨permuted_value root second bit last, last.link, last.stack, last.live, last.saved, ?_, ?_⟩, ?_⟩
    · have opened := scheduled_platform first.ran
      change platformState (rootEntry c.cpu) = platformState c.cpu at opened
      exact (scheduled_platform last.ran).trans (bit.result.platform.trans
        ((scheduled_platform second.ran).trans (root.result.platform.trans opened)))
    · rintro p (⟨r, listed, inside⟩ | own) outside
      · exact (last.cells p (.inl ⟨r, listed, inside⟩)).trans (first.keep_fixed root second bit listed p inside)
      · exact (outside own).elim
    · intro e present
      simp only [List.mem_append] at present
      rcases present with (((early | roots) | prep) | reversal) | final
      · exact first.access e early
      · exact include_access c.ready.root_protected c.ready.root_exclusive (root.access e roots)
      · exact second.accesses e prep
      · exact include_access (c.ready.reversal_protected second.ready) (c.ready.reversal_use second.ready) (bit.accesses e reversal)
      · exact last.accesses e final

end Crypto.Kzg.Domain.X86_64
