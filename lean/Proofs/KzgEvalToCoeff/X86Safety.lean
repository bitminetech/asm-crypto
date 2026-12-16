import Proofs.KzgEvalToCoeff.X86Finish
import Proofs.KzgEvalToCoeff.Answer

set_option autoImplicit false

namespace Crypto.Kzg.EvalToCoeff.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (Family LinkedSchedule)
open Crypto.Kzg.FrPow.X86_64 (abiPlatform)
open Crypto.KzgBitReversal (Index address)
open Crypto.KzgBitReversal.X86_64 (callScope callCode)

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

attribute [local irreducible] Crypto.KzgBitReversal.X86_64.callCode

structure Call (profile : Profile) (base : Val) where
  cpu : Cpu
  ready : Invocation profile base cpu
  image : FftImage ready

structure PublicCall {profile : Profile} {base : Val} (a b : Call profile base) : Prop where
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  roots : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi
  destination : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi
  link : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

structure Result (profile : Profile) (base : Val) (s out : Cpu) : Prop where
  value : Answer (poly s) (table s) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView out.mem)
  status : out.regs.get .rax = 0
  link : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  platform : abiPlatform out = abiPlatform s
  unchanged : ∀ p, (scope profile base s).protected p → ¬(scope profile base s).exclusive p → out.mem.read p = s.mem.read p

def stepBound (profile : Profile) : Nat :=
  (enterTrace 0 0).length + Crypto.Kzg.RootsOfUnity.Qualified.X86_64.stepBound 4096 +
    (reversalTrace profile 0 0).length + Crypto.KzgBitReversal.X86_64.stepBound 12 32 + 5 + Fft.X86_64.instructionBound 12 + finishCode.length

private theorem abi_of_platform {s t : Cpu} (h : platformState s = platformState t) :
    abiPlatform s = abiPlatform t :=
  congrArg (fun p => (p.1, p.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)) h

private theorem observation_length (ops : List Instr) (s : Cpu) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [observations, Crypto.HMACSHA256.X86_64.rangeEvents, List.length_cons, ih]

private theorem enter_count (a b : Val) : (enterTrace a b).length = (enterTrace 0 0).length := rfl
private theorem second_count (profile : Profile) (a b : Val) : (reversalTrace profile a b).length = (reversalTrace profile 0 0).length := rfl


inductive Scheduled {profile : Profile} {base : Val} (c : Call profile base) (env : Environment c.ready) :
    List Event → Cpu → Prop where
  | phases {before roots prepare reverse setup inner finish : List Event} {m : Mem} {mid entry done u after out : Cpu}
      (first : FirstCall c.ready env before m)
      (root : RootsRun c.ready env before.length m roots mid)
      (second : SecondCall (mid := mid) c.ready env (before.length + roots.length) prepare entry)
      (bit : ReversalRun c.ready second.ready env (before.length + roots.length + prepare.length) reverse done)
      (third : ThirdCall (mid := done) c.ready env
        (before.length + roots.length + prepare.length + reverse.length) setup u)
      (a : Launch c.ready env u (before.length + roots.length + prepare.length + reverse.length + setup.length))
      (fft : a.Run inner after)
      (last : FinishRun (reversed := after) c.ready env
        (before.length + roots.length + prepare.length + reverse.length + setup.length + inner.length) finish out) :
      Scheduled c env ((((((before ++ roots) ++ prepare) ++ reverse) ++ setup) ++ inner) ++ finish) out

theorem bound {profile : Profile} {before roots prep bit setup inner finish : List Event}
    (ea : Val) (eb : Val) (ec : Val) (ed : Val) (s : Cpu)
    (f : before = enterTrace ea eb) (r : roots.length ≤ Crypto.Kzg.RootsOfUnity.Qualified.X86_64.stepBound 4096)
    (p : prep = reversalTrace profile ea ec) (b : bit.length ≤ Crypto.KzgBitReversal.X86_64.stepBound 12 32)
    (h : setup = fftTrace profile ea ed) (t : inner.length ≤ Fft.X86_64.instructionBound 12)
    (g : finish = observations finishCode s) :
    ((((((before ++ roots) ++ prep) ++ bit) ++ setup) ++ inner) ++ finish).length ≤ stepBound profile := by
  simp only [List.length_append,f,p,h,g,observation_length,stepBound]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_refl _) r) (le_refl _))
      b) (le_refl _)) t) (le_refl _)

theorem Scheduled.safe {profile : Profile} {base : Val} {c : Call profile base} {env : Environment c.ready}
    {trace : List Event} {out : Cpu} (run : Scheduled c env trace out) :
    Result profile base c.cpu out ∧ ∀ e ∈ trace, CallAccess (scope profile base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  cases run with
  | phases first root second bit third a transform last =>
    refine ⟨⟨?_,last.status,last.link,last.stack,last.live,last.saved,?_,?_⟩,?_⟩
    · apply answer_of_cells c.ready.polyValid c.ready.tableValid (transform.answer a) (transform.roots a)
      exact fun p hit => Crypto.Kzg.FrPow.X86_64.same_cell_of_read (last.cells p (.inr (.inr hit.symm)))
    · have opened := scheduled_platform first.ran
      change platformState (rootEntry base c.cpu) = platformState c.cpu at opened
      exact (abi_of_platform (scheduled_platform last.ran)).trans
        (transform.result.platform.trans ((abi_of_platform (scheduled_platform third.ran)).trans
        ((abi_of_platform bit.result.platform).trans ((abi_of_platform (scheduled_platform second.ran)).trans
          (root.result.platform.trans (abi_of_platform opened))))))
    · rintro p (⟨r, listed, inside⟩ | own) outside
      · exact (last.cells p (.inl ⟨r, listed, inside⟩)).trans (transform.fixed a listed p inside)
      · exact (outside own).elim
    · intro e present
      simp only [List.mem_append] at present
      rcases present with (((((early | roots) | prep) | reversal) | setup) | core) | final
      · exact first.access e early
      · exact include_access c.ready.root_protected c.ready.root_exclusive (root.access e roots)
      · exact second.accesses e prep
      · exact include_access (c.ready.reversal_protected second.ready) (c.ready.reversal_use second.ready) (bit.accesses e reversal)
      · exact third.accesses e setup
      · exact transform.access e core
      · exact last.accesses e final

end Crypto.Kzg.EvalToCoeff.X86_64
