import Proofs.KzgInterpolate.RISCVTransform
import Proofs.KzgInterpolate.Answer

set_option autoImplicit false

namespace Crypto.Kzg.Interpolate.RISCV64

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
  roots : a.cpu.reg 12#5 = b.cpu.reg 12#5
  shift : a.cpu.reg 11#5 = b.cpu.reg 11#5
  destination : a.cpu.reg 10#5 = b.cpu.reg 10#5
  link : a.cpu.reg 1#5 = b.cpu.reg 1#5

structure Result (base : Addr) (s out : CPU) : Prop where
  value : Answer (poly s) (table s) s.mem out.mem
  pc : out.pc = base + 94#64
  stack : out.reg 2#5 = s.reg 2#5 - 112#64
  dest : out.reg 9#5 = s.reg 10#5
  roots : out.reg 18#5 = s.reg 12#5
  shift : out.reg 19#5 = s.reg 11#5
  saved : ∀ i : Fin 13, out.mem.read64 (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register
  read : ∀ p, (scope base s).protected p → s.mem.canRead p 1 = true → out.mem.canRead p 1 = true
  write : ∀ p, (scope base s).protected p → s.mem.canWrite p 1 = true → out.mem.canWrite p 1 = true
  fixedRegisters : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = s.reg r
  unchanged : ∀ p, (scope base s).protected p → ¬(scope base s).exclusive p → out.mem.cells p = s.mem.cells p

def stepBound : Nat :=
  rootFragment.length + Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.stepBound 64 + reversalFragment.length +
    (2 + Crypto.KzgBitReversal.RISCV64.stepBound 6 32) + fftFragment.length + Fft.RISCV64.instructionBound 6

inductive Scheduled {base : Addr} (c : Call base) (env : Environment base c.cpu) :
    List (List Access) → CPU → Prop where
  | phases {before roots prep reverse setup inner : List (List Access)} {start mid entry swapped u after : CPU}
      {mStart mRoot mCall mBit mFft mAfter : Machine}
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
      (alive : StateAgrees mAfter after) :
      Scheduled c env (((((before ++ roots) ++ prep) ++ reverse) ++ setup) ++ inner) after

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

open Crypto.RISCV64 (reg_put Width)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
section
variable {base : Addr} {s u v out : CPU} {env : Environment base s} {m n : Machine} {tick : Nat} {obs : List (List Access)}
def Grants (base : Addr) (s u v : CPU) :=
  ∀ a : Access, a.Within (scope base s).protected → a.permitted u.mem = true → a.permitted v.mem = true

theorem fft_permissions {entry : Addr} (path : Fft.RISCV64.SailRun entry env.schedule tick m u obs n out) :
    Grants base s u out := by
  intro a within grant
  induction path with
  | nil => exact grant
  | @cons t _ _ _ before _ op _ _ _ _ _ _ _ _ ih =>
    apply ih
    have eq := a.permitted_agrees before.mem (env.schedule.advance t before) _ (env.schedule.preserves t before) within
    have ok : a.permitted (before.write (env.schedule.advance t before)).mem = true := eq ▸ grant
    cases op with
    | shiftLeft => exact ok
    | core inner =>
      cases inner
      · exact Crypto.AES128CTR.RISCV64.Op.permitted_after _ _ a ok
      · exact ok

end
theorem Scheduled.safe {base : Addr} {c : Call base} {env : Environment base c.cpu}
    {trace : List (List Access)} {out : CPU} (run : Scheduled c env trace out) :
    Result base c.cpu out ∧ ∀ event ∈ trace, ∀ a ∈ event, CallAccess (scope base c.cpu) (memoryEvent a) := by
  cases run with
  | @phases before roots prep reverse setup inner start mid entry swapped u after
      mStart mRoot mCall mBit mFft mAfter first root second bit third a transform steps stable alive =>
    have ret := transform.returned a
    have ptr := bit.buffers first root second
    have h19 : (reversalEntry base mid).reg 19#5 = mid.reg 19#5 := by
      rw [reversalEntry, reversalCall, near_call_reg, reg_put, if_neg (by decide : (19#5 : Reg) ≠ 1#5)]
      simp (config := {decide := true}) only [reversalReady, Crypto.RISCV64.reg_advance, reg_put, if_neg]
    have table : (rootEntry base c.cpu).reg 19#5 = c.cpu.reg 11#5 := by
      rw [rootEntry, rootsCall, near_call_reg, reg_put, if_neg (by decide : (19#5 : Reg) ≠ 1#5)]
      simp (config := {decide := true}) only [rootsReady, Crypto.RISCV64.reg_advance, reg_put, if_pos, if_neg]
    have r19 : swapped.reg 19#5 = c.cpu.reg 11#5 :=
      (bit.result.saved 19#5 (by decide)).trans ((second.register_eq 19#5).trans
        (h19.trans ((root.result.saved ⟨4,by decide⟩).trans table)))
    have grants := fft_permissions (env := env) steps
    refine ⟨⟨⟨transform.answer a,transform.roots a⟩,ret.1,ret.2.1,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    · have reg : u.reg 9#5 = (fftEntry base swapped).reg 9#5 := by
        unfold CPU.reg
        rw [third.agree.registers]
      have prev : (fftEntry base swapped).reg 9#5 = swapped.reg 9#5 := by
        rw [fftEntry, fftCall, near_call_reg, fftReady]
        simp only [reg_put,Crypto.RISCV64.reg_advance]
        rfl
      exact (transform.result.saved ⟨2,by decide⟩).trans (reg.trans (prev.trans ptr.1))
    · have reg : u.reg 18#5 = (fftEntry base swapped).reg 18#5 := by
        unfold CPU.reg
        rw [third.agree.registers]
      have prev : (fftEntry base swapped).reg 18#5 = swapped.reg 18#5 := by
        rw [fftEntry, fftCall, near_call_reg, fftReady]
        simp only [reg_put,Crypto.RISCV64.reg_advance]
        rfl
      exact (transform.result.saved ⟨3,by decide⟩).trans (reg.trans (prev.trans ptr.2))
    · have reg : u.reg 19#5 = (fftEntry base swapped).reg 19#5 := by
        unfold CPU.reg
        rw [third.agree.registers]
      have prev : (fftEntry base swapped).reg 19#5 = swapped.reg 19#5 := by
        rw [fftEntry, fftCall, near_call_reg, fftReady]
        simp only [reg_put,Crypto.RISCV64.reg_advance]
        rfl
      exact (transform.result.saved ⟨4,by decide⟩).trans (reg.trans (prev.trans r19))
    · intro i
      refine Eq.trans ?_ (bit.saved_word first root second i)
      rw [← saves_base]
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hit := caller_region_contains_offset _ c.ready.saves_valid (8 * i.val+j.val) (by
        change 8 * i.val + j.val < 112;have := i.isLt;have := j.isLt;omega)
      have eq := third.agree.memory _ (.inr (.inl (c.ready.saves_inside _ hit)))
      rw [(fft_entry_edge (bit.arguments first root second).1).2.2] at eq
      exact (transform.saved a _ hit).trans eq.symm
    · intro p held ok
      have inside : (Access.read p .byte).Within (scope base c.cpu).protected := by
        intro i hi
        have z : i = 0 := by change i < 1 at hi; omega
        simpa [z] using held
      have pre : (Access.read p .byte).permitted u.mem = true := by
        simpa [Access.permitted,Width.bytes,Nat.mod_one] using (a.h.read p held ok)
      simpa [Access.permitted,Width.bytes,Nat.mod_one] using grants _ inside pre
    · intro p held ok
      have inside : (Access.write p .byte).Within (scope base c.cpu).protected := by
        intro i hi
        have z : i = 0 := by change i < 1 at hi; omega
        simpa [z] using held
      have pre : (Access.write p .byte).permitted u.mem = true := by
        simpa [Access.permitted,Width.bytes,Nat.mod_one] using (a.h.write p held ok)
      simpa [Access.permitted,Width.bytes,Nat.mod_one] using grants _ inside pre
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
      have fftReg : out.reg r = u.reg r := by
        rcases List.mem_cons.mp member with rfl | h
        · exact transform.result.gp
        · obtain rfl := List.mem_singleton.mp h
          exact transform.result.tp
      rw [fftReg,reg,fft_fixed_regs swapped r member,reverseReg,
        second.register_eq r,reverse_fixed_regs mid r member,keepRoot,root_fixed_regs c.cpu r member]
    · rintro p (fixed | exclusive) outside
      · exact transform.fixed a p fixed
      · exact (outside exclusive).elim
    · intro e seen a member
      simp only [List.mem_append] at seen
      rcases seen with ((((early | roots) | prep) | reversal) | setup) | core
      · exact first.access e early a member
      · exact include_access c.ready.root_protected c.ready.root_use (root.accesses e roots a member)
      · exact second.accesses e prep a member
      · exact include_access (reverse_protected base c.cpu) (fun _ h => .inr (.inr h)) (bit.access e reversal a member)
      · exact third.accesses e setup a member
      · exact transform.access e core a member

/-- The positive Sail claim refers to the exact linked phases, using one physical machine and accumulated ticks. -/
def SailExecution {base : Addr} (c : Call base) (env : Environment base c.cpu)
    (trace : List (List Access)) (mAfter : Machine) (out : CPU) : Prop :=
  ∃ (before roots prepare reverse setup inner : List (List Access)) (start mid entry swapped u : CPU)
    (mStart mRoot mCall mBit mFft : Machine),
    trace = (((((before ++ roots) ++ prepare) ++ reverse) ++ setup) ++ inner) ∧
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
      (before.length + roots.length + prepare.length + reverse.length + setup.length) mFft u inner mAfter out ∧
    Crypto.BlsClearCofactor.RISCV64.Retirement env.schedule
      (before.length + roots.length + prepare.length + reverse.length + setup.length) mFft u inner mAfter out ∧
    StateAgrees mAfter out ∧ SystemRegistersAgree env.machine mAfter

theorem Scheduled.positive {base : Addr} {c : Call base} {env : Environment base c.cpu}
    {trace : List (List Access)} {out : CPU} (run : Scheduled c env trace out) :
    ∃ m, SailExecution c env trace m out ∧ StateAgrees m out ∧ SystemRegistersAgree env.machine m := by
  cases run with
  | phases first root second bit third a transform steps stable alive =>
    have sys := first.stable.trans (root.stable.trans (second.system.trans (bit.system.trans
        (third.system.trans stable))))
    refine ⟨_,?_,alive,sys⟩
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,
      first.ran,root.ran,second.ran,⟨_,_,second.reversal_scope first root,bit.ran⟩,
      third.ran,steps,steps.retirement,alive,
      first.stable.trans (root.stable.trans (second.system.trans (bit.system.trans
        (third.system.trans stable))))⟩

theorem observations_length (ops : List Crypto.X25519.Invert.RISCV64.Op) (s : CPU) :
    (Crypto.X25519.Invert.RISCV64.observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [Crypto.X25519.Invert.RISCV64.observations, List.length_cons, ih]

theorem total_bound {first roots prep bit setup inner : List (List Access)}
    (a : first.length = rootFragment.length)
    (b : roots.length ≤ Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.stepBound 64)
    (c : prep.length = reversalFragment.length)
    (d : bit.length ≤ 2 + Crypto.KzgBitReversal.RISCV64.stepBound 6 32)
    (h : setup.length = fftFragment.length)
    (t : inner.length ≤ Fft.RISCV64.instructionBound 6) :
    (((((first ++ roots) ++ prep) ++ bit) ++ setup) ++ inner).length ≤ stepBound := by
  simp only [List.length_append,a,c,h,stepBound]
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_refl _) b) (le_refl _))
      d) (le_refl _)) t

end Crypto.Kzg.Interpolate.RISCV64
