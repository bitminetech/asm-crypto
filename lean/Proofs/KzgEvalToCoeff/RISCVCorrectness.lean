import Proofs.KzgEvalToCoeff.RISCVFinish
import Proofs.KzgEvalToCoeff.Answer

set_option autoImplicit false

namespace Crypto.Kzg.EvalToCoeff.RISCV64

open Crypto.RISCV64 (Addr CPU Access Reg memoryEvent)
open Crypto.Baseline (BorrowScope AccessEvent CallAccess)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)
open Crypto.KzgBitReversal (Index address)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

structure Call (base : Addr) where
  cpu : CPU
  ready : Invocation base cpu
  image : FftImage base cpu

structure PublicCall {base : Addr} (a b : Call base) : Prop where
  stack : a.cpu.reg 2#5 = b.cpu.reg 2#5
  roots : a.cpu.reg 11#5 = b.cpu.reg 11#5
  destination : a.cpu.reg 10#5 = b.cpu.reg 10#5
  link : a.cpu.reg 1#5 = b.cpu.reg 1#5

structure Result (base : Addr) (s out : CPU) : Prop where
  value : Answer (poly s) (table s) s.mem out.mem
  status : out.reg 10#5 = 0
  link : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  fixedRegisters : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = s.reg r
  unchanged : ∀ p, (scope base s).protected p → ¬(scope base s).exclusive p → out.mem.cells p = s.mem.cells p

def stepBound : Nat :=
  rootFragment.length + Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.stepBound 4096 + reversalFragment.length +
    (2 + Crypto.KzgBitReversal.RISCV64.stepBound 12 32) + fftFragment.length + Fft.RISCV64.instructionBound 12 + finishFragment.length

inductive Scheduled {base : Addr} (c : Call base) (env : Environment base c.cpu) :
    List (List Access) → CPU → Prop where
  | phases {before roots prep reverse setup inner finish : List (List Access)} {start mid entry swapped u after out : CPU}
      {mStart mRoot mCall mBit mFft mAfter mFinish : Machine}
      (first : FirstCall c.ready env before mStart start)
      (root : RootsRun c.ready env before mStart start roots mRoot mid)
      (second : SecondCall (mid := mid) c.ready env (before.length + roots.length) mRoot prep mCall entry)
      (bit : ReversalRun first root second reverse mBit swapped)
      (third : ThirdCall (mid := swapped) c.ready env
        (before.length + roots.length + prep.length + reverse.length) mBit setup mFft u)
      (a : Launch c.ready env u
        (before.length + roots.length + prep.length + reverse.length + setup.length) mFft)
      (transform : a.Run inner after)
      (steps : Fft.RISCV64.SailRun u.pc env.schedule
        (before.length + roots.length + prep.length + reverse.length + setup.length) mFft u inner mAfter after)
      (stable : SystemRegistersAgree mFft mAfter)
      (last : FinishRun (env := env)
        (start := before.length + roots.length + prep.length + reverse.length + setup.length + inner.length)
        (mBit := mAfter) (reversed := after) finish mFinish out) :
      Scheduled c env ((((((before ++ roots) ++ prep) ++ reverse) ++ setup) ++ inner) ++ finish) out

open Crypto.HMACSHA256.RISCV64 (enteredFrame_reg)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (near_call_reg)
open Crypto.ARM64.Imported (read8_of_cell)

private theorem root_fixed_regs {base : Addr} (s : CPU) (r : Reg) (member : r ∈ [3#5, 4#5]) :
    (rootEntry base s).reg r = s.reg r := by
  have r2 : r ≠ 2#5 := by rcases List.mem_cons.mp member with rfl | h <;> first | decide | obtain rfl := List.mem_singleton.mp h; decide
  have retained : (framed 0 s).reg r = s.reg r := by
    rw [(entered_frame_matches s).1, enteredFrame_reg _ _ _ r2]
  rw [rootEntry, rootsCall, near_call_reg, rootsReady]
  rcases List.mem_cons.mp member with rfl | h
  · simp only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
    exact retained
  · obtain rfl := List.mem_singleton.mp h
    simp only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
    exact retained

private theorem reverse_fixed_regs {base : Addr} (s : CPU) (r : Reg) (member : r ∈ [3#5, 4#5]) :
    (reversalEntry base s).reg r = s.reg r := by
  rw [reversalEntry, reversalCall, near_call_reg, reversalReady]
  rcases List.mem_cons.mp member with rfl | h
  · simp only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
    rfl
  · obtain rfl := List.mem_singleton.mp h
    simp only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
    rfl

private theorem fft_fixed_regs {base : Addr} (s : CPU) (r : Reg) (member : r ∈ [3#5, 4#5]) :
    (fftEntry base s).reg r = s.reg r := by
  rw [fftEntry, fftCall, near_call_reg, fftReady]
  rcases List.mem_cons.mp member with rfl | h
  · simp only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
    rfl
  · obtain rfl := List.mem_singleton.mp h
    simp only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
    rfl

private theorem include_access {parent child : BorrowScope} {e : AccessEvent}
    (read : ∀ p, child.protected p → parent.protected p) (write : ∀ p, child.exclusive p → parent.exclusive p)
    (rights : CallAccess child e) : CallAccess parent e :=
  ⟨fun p h => read p (rights.1 p h), fun p h => write p (rights.2.1 p h), rights.2.2.1, rights.2.2.2⟩

theorem Scheduled.safe {base : Addr} {c : Call base} {env : Environment base c.cpu}
    {trace : List (List Access)} {out : CPU} (run : Scheduled c env trace out) :
    Result base c.cpu out ∧ ∀ event ∈ trace, ∀ a ∈ event, CallAccess (scope base c.cpu) (memoryEvent a) := by
  cases run with
  | @phases before roots prep reverse setup inner finish start mid entry swapped u after out
      mStart mRoot mCall mBit mFft mAfter mFinish first root second bit third a transform steps stable last =>
    refine ⟨⟨?_,last.status,last.link,last.stack,last.saved,?_,?_⟩,?_⟩
    · apply answer_of_cells c.ready.polyValid c.ready.tableValid (transform.answer a) (transform.roots a)
      exact fun p hit => last.cells p (.inr (.inr hit.symm))
    · intro r member
      have keepRoot : mid.reg r = (rootEntry base c.cpu).reg r := by
        rcases List.mem_cons.mp member with rfl | h
        · exact root.result.globalPointer
        · obtain rfl := List.mem_singleton.mp h
          exact root.result.threadPointer
      have reverseReg : swapped.reg r = entry.reg r := by
        apply bit.result.saved
        rcases List.mem_cons.mp member with rfl | h
        · decide
        · obtain rfl := List.mem_singleton.mp h
          decide
      have reg : u.reg r = (fftEntry base swapped).reg r := by
        unfold CPU.reg
        rw [third.agree.registers]
      have fftReg : after.reg r = u.reg r := by
        rcases List.mem_cons.mp member with rfl | h
        · exact transform.result.gp
        · obtain rfl := List.mem_singleton.mp h
          exact transform.result.tp
      rw [last.fixedRegs _ member,fftReg,reg,fft_fixed_regs swapped r member,reverseReg,
        second.register_eq r,reverse_fixed_regs mid r member,keepRoot,root_fixed_regs c.cpu r member]
    · rintro p (fixed | exclusive) outside
      · exact (last.cells p (.inl fixed)).trans (transform.fixed a p fixed)
      · exact (outside exclusive).elim
    · intro e seen a member
      simp only [List.mem_append] at seen
      rcases seen with (((((early | roots) | prep) | reversal) | setup) | core) | final
      · exact first.access e early a member
      · exact include_access c.ready.root_protected c.ready.root_use (root.accesses e roots a member)
      · exact second.accesses e prep a member
      · exact include_access (reverse_protected base c.cpu) (fun _ h => .inr (.inr h)) (bit.access e reversal a member)
      · exact third.accesses e setup a member
      · exact transform.access e core a member
      · exact last.accesses e final a member

/-- The positive Sail claim refers to the exact linked phases, using one physical machine and accumulated ticks. -/
def SailExecution {base : Addr} (c : Call base) (env : Environment base c.cpu)
    (trace : List (List Access)) (out : CPU) : Prop :=
  ∃ (before roots prepare reverse setup inner finish : List (List Access)) (start mid entry swapped u after : CPU)
    (mStart mRoot mCall mBit mFft mAfter mFinish : Machine),
    trace = (((((before ++ roots) ++ prepare) ++ reverse) ++ setup) ++ inner) ++ finish ∧
    SailWrapper env.schedule 0 env.machine c.cpu before mStart start ∧
    Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.SailRun (narrow env.schedule c.ready.root_protected)
      before.length mStart start roots mRoot mid ∧
    SailWrapper env.schedule (before.length + roots.length) mRoot mid prepare mCall entry ∧
    (∃ (borrow : BorrowScope) (subset : ∀ p, borrow.protected p → (scope base c.cpu).protected p),
    borrow = reverseScope base c.cpu ∧ BitSail (narrow env.schedule subset)
      (before.length + roots.length + prepare.length) mCall entry reverse mBit swapped) ∧
    SailWrapper env.schedule (before.length + roots.length + prepare.length + reverse.length)
      mBit swapped setup mFft u ∧
    Fft.RISCV64.SailRun u.pc env.schedule
      (before.length + roots.length + prepare.length + reverse.length + setup.length) mFft u inner mAfter after ∧
    Crypto.BlsClearCofactor.RISCV64.Retirement env.schedule
      (before.length + roots.length + prepare.length + reverse.length + setup.length) mFft u inner mAfter after ∧
    SailWrapper env.schedule
      (before.length + roots.length + prepare.length + reverse.length + setup.length + inner.length)
      mAfter after finish mFinish out ∧
    StateAgrees mFinish out ∧ SystemRegistersAgree env.machine mFinish

theorem Scheduled.positive {base : Addr} {c : Call base} {env : Environment base c.cpu}
    {trace : List (List Access)} {out : CPU} (run : Scheduled c env trace out) :
    SailExecution c env trace out := by
  cases run with
  | phases first root second bit third a transform steps stable last =>
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,
      first.ran,root.ran,second.ran,⟨_,_,second.reversal_scope first root,bit.ran⟩,
      third.ran,steps,steps.retirement,last.ran,last.alive,
      first.stable.trans (root.stable.trans (second.system.trans (bit.system.trans
        (third.system.trans (stable.trans last.system)))))⟩

theorem observations_length (ops : List Crypto.X25519.Invert.RISCV64.Op) (s : CPU) :
    (Crypto.X25519.Invert.RISCV64.observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [Crypto.X25519.Invert.RISCV64.observations, List.length_cons, ih]

theorem epilogue_count (pc sp : Addr) :
    (Crypto.HMACSHA256.RISCV64.epilogueEvents .key pc sp).length = finishFragment.length := rfl


theorem total_bound {first roots prep bit setup inner finish : List (List Access)}
    (a : first.length = rootFragment.length)
    (b : roots.length ≤ Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.stepBound 4096)
    (c : prep.length = reversalFragment.length)
    (d : bit.length ≤ 2 + Crypto.KzgBitReversal.RISCV64.stepBound 12 32)
    (h : setup.length = fftFragment.length)
    (t : inner.length ≤ Fft.RISCV64.instructionBound 12) (e : finish.length = finishFragment.length) :
    ((((((first ++ roots) ++ prep) ++ bit) ++ setup) ++ inner) ++ finish).length ≤ stepBound := by
  simp only [List.length_append,a,c,h,e,stepBound]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_refl _) b) (le_refl _))
      d) (le_refl _)) t) (le_refl _)

end Crypto.Kzg.EvalToCoeff.RISCV64
