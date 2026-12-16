import Proofs.KzgInterpolate.ARMFinish
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
namespace Crypto.Kzg.Interpolate.ARM64
open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation ModeledCPUABI observedAccessEvent)
open Crypto.HMACSHA256.ARM64 (frameReturnEvents)
open Crypto.HMACSHA256 (BorrowedNative)

structure FullCall (base : Word) extends Call base where
  basis : Basis base cpu
  inverse : InverseImage base cpu
  shift : ShiftImage base cpu

structure Context {base : Word} (c : FullCall base) where
  memory : FullEnvironment base c.cpu
  fpcr : BitVec 32

variable {base : Word} {c : FullCall base} {e : Context c}

def Context.early (e : Context c) : Ambient c.toCall := ⟨e.memory.restrict,e.fpcr⟩

def traceOf (base : Word) (s : State) (pre inv scale : List InstructionObservation) :=
  pre ++ invertWrapperTrace base (localStack s) ++ inv ++ shiftWrapperTrace base (localStack s) ++ scale ++
    frameReturnEvents (base + 116#64) (localStack s) 96 (s.readReg64 .lr)

structure Route {base : Word} (c : FullCall base) (e : Context c)
    (pre inv scale : List InstructionObservation) (out : State) where
  inner : List InstructionObservation
  mid : State
  u : State
  v : State
  w : State
  z : State
  early : Scheduled c.toCall e.early inner pre mid
  first : Transition c.ready e.memory pre.length mid (invertWrapperTrace base (localStack c.cpu)) u
  a : Inverting c.ready e.memory u (pre.length + 3) e.fpcr
  inverse : a.Run inv v
  second : Transition c.ready e.memory (pre.length + 3 + inv.length) v (shiftWrapperTrace base (localStack c.cpu)) w
  b : Shifting c.ready e.memory.restrict w (pre.length + 3 + inv.length + 4) e.fpcr
  shift : b.Run scale z
  last : FinishRun (state := z) c.ready e.memory.restrict (pre.length + 3 + inv.length + 4 + scale.length)
    (frameReturnEvents (base + 116#64) (localStack c.cpu) 96 (c.cpu.readReg64 .lr)) out

theorem close {pre inner inv scale : List InstructionObservation} {mid u v w z : State}
    (early : Scheduled c.toCall e.early inner pre mid)
    (first : Transition c.ready e.memory pre.length mid (invertWrapperTrace base (localStack c.cpu)) u)
    (a : Inverting c.ready e.memory u (pre.length + 3) e.fpcr) (inverse : a.Run inv v)
    (second : Transition c.ready e.memory (pre.length + 3 + inv.length) v (shiftWrapperTrace base (localStack c.cpu)) w)
    (b : Shifting c.ready e.memory.restrict w (pre.length + 3 + inv.length + 4) e.fpcr)
    (shift : b.Run scale z) :
    ∃ out, Nonempty (Route c e pre inv scale out) := by
  have ready := early.safe.2.1.ready.move c.ready b.h.stack (fun p h =>
    (second.cells p (.inr (.inl (c.ready.saved_inside p h)))).trans ((inverse.saved a h).trans
      (first.cells p (.inr (.inl (c.ready.saved_inside p h))))))
  obtain ⟨out,final⟩ := shift.finish b ready (fun p h =>
    (second.cells p (.inl (static_held h))).trans (inverse.fixed a h))
  exact ⟨out,⟨⟨inner,mid,u,v,w,z,early,first,a,inverse,second,b,shift,final⟩⟩⟩

def limit := stepBound + 3 + FrInverse.Qualified.ARM64.stepBound + 4 +
  ShiftVals.ARM64.instructionBound 64 + 7

def Native {base : Word} (c : FullCall base) (e : Context c) (trace : List InstructionObservation) (out : State) :=
  ∃ pre inv scale, trace = traceOf base c.cpu pre inv scale ∧ Nonempty (Route c e pre inv scale out)

theorem paired {a b : FullCall base} (x : Context a) (y : Context b) (shared : PublicCall a.toCall b.toCall) :
    ∃ trace l r, Native a x trace l ∧ Native b y trace r ∧ trace.length ≤ limit := by
  obtain ⟨pre,p,q,inner,left,right⟩ := paired_scheduled x.early y.early shared
  obtain ⟨u,first,h⟩ := left.safe.2.1.invert a.ready x.memory pre.length
  obtain ⟨u',first',h'⟩ := right.safe.2.1.invert b.ready y.memory pre.length
  let i : Inverting a.ready x.memory u (pre.length + 3) x.fpcr := ⟨h,a.basis,a.inverse⟩
  let j : Inverting b.ready y.memory u' (pre.length + 3) y.fpcr := ⟨h',b.basis,b.inverse⟩
  obtain ⟨v,v',inv,invA,invB,bi⟩ := i.pair j shared.stack
    (by simp only [shiftInput,shared.shift]) (by simp only [inverseSlot,table,shared.roots])
  obtain ⟨w,second,g⟩ := invA.enter_shift
  obtain ⟨w',second',g'⟩ := invB.enter_shift
  let k : Shifting a.ready x.memory.restrict w (pre.length + 3 + inv.length + 4) x.fpcr := ⟨g,a.shift⟩
  let n : Shifting b.ready y.memory.restrict w' (pre.length + 3 + inv.length + 4) y.fpcr := ⟨g',b.shift⟩
  obtain ⟨z,z',scale,scA,scB,bs⟩ := k.pair n shared.stack (by simp only [args,shared.destination,shared.roots])
  obtain ⟨l,ra⟩ := close left first i invA second k scA
  obtain ⟨r,rb⟩ := close right first' j invB second' n scB
  refine ⟨_,l,r,⟨pre,inv,scale,rfl,ra⟩,⟨pre,inv,scale,?_,rb⟩,?_⟩
  · simp only [traceOf,localStack,shared.link,shared.stack]
  · simp only [traceOf,List.length_append]
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right left.safe.1 3) bi) 4) bs) 7

end Crypto.Kzg.Interpolate.ARM64
