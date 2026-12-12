import Proofs.KzgDomain.Qualified.RISCVValue

set_option autoImplicit false

namespace Crypto.Kzg.Domain.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU Access Reg memoryEvent)
open Crypto.Baseline (BorrowScope AccessEvent CallAccess)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)
open Crypto.KzgBitReversal (Index address)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

structure Call (base : Addr) where
  cpu : CPU
  ready : Invocation base cpu

structure PublicCall {base : Addr} (a b : Call base) : Prop where
  stack : a.cpu.reg 2#5 = b.cpu.reg 2#5
  destination : a.cpu.reg 10#5 = b.cpu.reg 10#5
  link : a.cpu.reg 1#5 = b.cpu.reg 1#5

structure Result (base : Addr) (s out : CPU) : Prop where
  value : ∀ (i : Index 12) (j : Fin 32),
    UInt8.ofBitVec (out.mem.read8 (address (s.reg 10#5) i j)) =
      (reference[i.val]'(by rw [reference_size]; exact i.isLt))[j.val]
  decoded : ∀ i : Index 12,
    let word := Vector.ofFn fun j : Fin 32 => UInt8.ofBitVec (out.mem.read8 (address (s.reg 10#5) i j))
    EthLib.Base.ByteOrder.ofLE word < Crypto.Kzg.FrSub.modulus ∧ Crypto.Kzg.FrInverse.decode word =
      (EthLib.Cryptography.Kzg.rootsOfUnityBrp 4096)[i.val]'(by rw [upstream_size]; exact i.isLt)
  status : out.reg 10#5 = 0
  link : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  fixedRegisters : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = s.reg r
  unchanged : ∀ p, (scope base s).protected p → ¬(scope base s).exclusive p → out.mem.cells p = s.mem.cells p

def stepBound : Nat :=
  rootFragment.length + Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.stepBound 4096 + reversalFragment.length +
    (2 + Crypto.KzgBitReversal.RISCV64.stepBound 12 32) + finishFragment.length

inductive Scheduled {base : Addr} (c : Call base) (env : Environment base c.cpu) :
    List (List Access) → CPU → Prop where
  | phases {before roots prep reverse finish : List (List Access)} {start mid entry swapped out : CPU}
      {mStart mRoot mCall mBit mFinish : Machine}
      (first : FirstCall c.ready env before mStart start)
      (root : RootsRun c.ready env before mStart start roots mRoot mid)
      (second : SecondCall (mid := mid) c.ready env (before.length + roots.length) mRoot prep mCall entry)
      (bit : ReversalRun first root second reverse mBit swapped)
      (last : FinishRun (env := env) (firstEvents := before) (rootEvents := roots) (callEvents := prep)
        (bitEvents := reverse) (mBit := mBit) (reversed := swapped) finish mFinish out) :
      Scheduled c env ((((before ++ roots) ++ prep) ++ reverse) ++ finish) out

private theorem include_access {parent child : BorrowScope} {e : AccessEvent}
    (read : ∀ p, child.protected p → parent.protected p) (write : ∀ p, child.exclusive p → parent.exclusive p)
    (rights : CallAccess child e) : CallAccess parent e :=
  ⟨fun p h => read p (rights.1 p h), fun p h => write p (rights.2.1 p h), rights.2.2.1, rights.2.2.2⟩

theorem Scheduled.safe {base : Addr} {c : Call base} {env : Environment base c.cpu}
    {trace : List (List Access)} {out : CPU} (run : Scheduled c env trace out) :
    Result base c.cpu out ∧ ∀ event ∈ trace, ∀ a ∈ event, CallAccess (scope base c.cpu) (memoryEvent a) := by
  cases run with
  | phases first root second bit last =>
    refine ⟨⟨permuted_value first root second bit last, ?_, last.status, last.link, last.stack, last.saved,
      fixed_registers first root second bit last, ?_⟩, ?_⟩
    · intro i
      have word : (Vector.ofFn fun j : Fin 32 => UInt8.ofBitVec (out.mem.read8 (address (c.cpu.reg 10#5) i j))) =
          reference[i.val]'(by rw [reference_size]; exact i.isLt) := by
        apply Vector.ext
        intro j fit
        simp only [Vector.getElem_ofFn]
        exact permuted_value first root second bit last i ⟨j, fit⟩
      rw [word]
      exact canonical_and_decoded i
    · rintro p (fixed | exclusive) outside
      · exact (last.cells p (.inl fixed)).trans (bit.fixed first root second p fixed)
      · exact (outside exclusive).elim
    · intro e seen a member
      simp only [List.mem_append] at seen
      rcases seen with (((early | roots) | prep) | reversal) | final
      · exact first.access e early a member
      · exact include_access c.ready.root_protected c.ready.root_use (root.accesses e roots a member)
      · exact second.accesses e prep a member
      · exact include_access (reverse_protected base c.cpu) (fun _ h => .inr h) (bit.access e reversal a member)
      · exact last.accesses e final a member

/-- The positive Sail claim refers to the exact linked phases, using one physical machine and accumulated ticks. -/
def SailExecution {base : Addr} (c : Call base) (env : Environment base c.cpu)
    (trace : List (List Access)) (out : CPU) : Prop :=
  ∃ (before roots prepare reverse finish : List (List Access)) (start mid entry swapped : CPU)
    (mStart mRoot mCall mBit mFinish : Machine),
    trace = (((before ++ roots) ++ prepare) ++ reverse) ++ finish ∧
    SailWrapper env.schedule 0 env.machine c.cpu before mStart start ∧
    Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.SailRun (narrow env.schedule c.ready.root_protected)
      before.length mStart start roots mRoot mid ∧
    SailWrapper env.schedule (before.length + roots.length) mRoot mid prepare mCall entry ∧
    (∃ (borrow : BorrowScope) (subset : ∀ p, borrow.protected p → (scope base c.cpu).protected p),
    borrow = reverseScope base c.cpu ∧ BitSail (narrow env.schedule subset)
      (before.length + roots.length + prepare.length) mCall entry reverse mBit swapped) ∧
    SailWrapper env.schedule (before.length + roots.length + prepare.length + reverse.length)
      mBit swapped finish mFinish out ∧
    StateAgrees mFinish out ∧ SystemRegistersAgree env.machine mFinish

theorem Scheduled.positive {base : Addr} {c : Call base} {env : Environment base c.cpu}
    {trace : List (List Access)} {out : CPU} (run : Scheduled c env trace out) :
    SailExecution c env trace out := by
  cases run with
  | phases first root second bit last =>
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, first.ran, root.ran, second.ran, ⟨_, _, second.reversal_scope first root, bit.ran⟩, last.ran,
      last.alive, first.stable.trans (root.stable.trans (second.system.trans (bit.system.trans last.system)))⟩

private theorem observations_length (ops : List Crypto.X25519.Invert.RISCV64.Op) (s : CPU) :
    (Crypto.X25519.Invert.RISCV64.observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [Crypto.X25519.Invert.RISCV64.observations, List.length_cons, ih]

private theorem epilogue_count (pc sp : Addr) :
    (Crypto.HMACSHA256.RISCV64.epilogueEvents .key pc sp).length = finishFragment.length := rfl

private theorem total_bound {first roots prep bit finish : List (List Access)}
    {firstN rootsN prepN bitN finishN : Nat}
    (a : first.length = firstN) (b : roots.length ≤ rootsN) (c : prep.length = prepN)
    (d : bit.length ≤ bitN) (e : finish.length = finishN) :
    ((((first ++ roots) ++ prep) ++ bit) ++ finish).length ≤ firstN + rootsN + prepN + bitN + finishN := by
  simp only [List.length_append, a, c, e]
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_left b _) _) d) _

set_option maxRecDepth 8192 in
theorem executable {base : Addr} (c : Call base) (env : Environment base c.cpu) :
    ∃ trace out, Scheduled c env trace out ∧ trace.length ≤ stepBound := by
  obtain ⟨before, mStart, start, first⟩ := c.ready.first_call env
  obtain ⟨roots, mRoot, mid, root, bound⟩ := first.run_roots
  obtain ⟨prep, mCall, entry, second⟩ := first.second_call root
  obtain ⟨reverse, mBit, swapped, bit⟩ := second.run_reversal first root
  obtain ⟨finish, mFinish, out, last⟩ := bit.run_finish first root second
  have scheduled : Scheduled c env ((((before ++ roots) ++ prep) ++ reverse) ++ finish) out :=
    .phases first root second bit last
  have firstSteps := (congrArg List.length first.nativeTrace).trans (observations_length _ _)
  have prepSteps := (congrArg List.length second.nativeTrace).trans (observations_length _ _)
  have finalSteps := (congrArg List.length last.tracePublic).trans (epilogue_count _ _)
  exact ⟨_, out, scheduled, total_bound firstSteps bound prepSteps bit.bound finalSteps⟩

end Crypto.Kzg.Domain.Qualified.RISCV64
