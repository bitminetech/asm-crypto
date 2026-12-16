import Proofs.KzgInterpolate.X86Finish
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
namespace Crypto.Kzg.Interpolate.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess savedReg)
open Crypto.Kzg.FrPow.X86_64 (abiPlatform same_cell_of_read)
open Crypto.HMACSHA256 (BorrowedNative)

structure FullCall (profile : Profile) (base : Val) extends Call profile base where
  basis : Basis profile base cpu
  inverse : InverseImage ready
  shift : ShiftImage ready
  invertTarget : canonical (invertBase profile base) = true
  shiftTarget : canonical (shiftBase profile base) = true

variable {profile : Profile} {base : Val} {c : FullCall profile base} {e : FullEnvironment profile base c.cpu}

def traceOf (profile : Profile) (base : Val) (s : Cpu) (pre inv scale finish : List Event) :=
  pre ++ invertTrace profile base (s.regs.get .rsp - 56#64) ++ inv ++
    shiftTrace profile base (s.regs.get .rsp - 56#64) ++ scale ++ finish

structure Route {profile : Profile} {base : Val} (c : FullCall profile base)
    (e : FullEnvironment profile base c.cpu) (pre inv scale finish : List Event) (out : Cpu) where
  mid : Cpu
  u : Cpu
  v : Cpu
  w : Cpu
  z : Cpu
  early : Scheduled c.toCall (restrictEnv e) pre mid
  first : Transition c.ready (restrictEnv e) pre.length mid (invertTrace profile base (c.cpu.regs.get .rsp - 56#64)) u
  a : Inverting c.ready e u (pre.length + 3)
  inverse : a.Run inv v
  second : Transition c.ready (restrictEnv e) (pre.length + 3 + inv.length) v
    (shiftTrace profile base (c.cpu.regs.get .rsp - 56#64)) w
  b : Shifting c.ready (restrictEnv e) w (pre.length + 3 + inv.length + 4)
  shift : b.Run scale z
  last : FinishRun (reversed := z) c.ready (restrictEnv e) (pre.length + 3 + inv.length + 4 + scale.length)
    finish out

theorem close {pre inv scale : List Event} {mid u v w z : Cpu}
    (early : Scheduled c.toCall (restrictEnv e) pre mid)
    (first : Transition c.ready (restrictEnv e) pre.length mid (invertTrace profile base (c.cpu.regs.get .rsp - 56#64)) u)
    (a : Inverting c.ready e u (pre.length + 3)) (inverse : a.Run inv v)
    (second : Transition c.ready (restrictEnv e) (pre.length + 3 + inv.length) v
      (shiftTrace profile base (c.cpu.regs.get .rsp - 56#64)) w)
    (b : Shifting c.ready (restrictEnv e) w (pre.length + 3 + inv.length + 4))
    (shift : b.Run scale z) :
    ∃ out, Nonempty (Route c e pre inv scale (observations finishCode z) out) := by
  have stable (p : Val) (h : (outerSaves c.cpu).Contains p) : w.mem.read p = mid.mem.read p := by
    have held : (scope profile base c.cpu).protected p := .inr (.inl (c.ready.outer_saves_inside _ h))
    have away := c.ready.saved_not_link h
    exact (second.stable p held away).trans ((inverse.saved a h).trans (first.stable p held away))
  obtain ⟨obs,out,final⟩ := shift.finish b
    (fun p h => (second.shared p (static_held h)).trans (inverse.fixed a h)) stable early.safe.1.saved
  have same := final.nativeTrace
  subst obs
  exact ⟨out,⟨⟨mid,u,v,w,z,early,first,a,inverse,second,b,shift,final⟩⟩⟩

def limit (n : Nat) := n + 3 + FrPow.X86_64.Inverse.stepBound + 4 +
  ShiftVals.X86_64.stepBound 64 + finishCode.length

def Native {profile : Profile} {base : Val} (c : FullCall profile base) (e : FullEnvironment profile base c.cpu)
    (trace : List Event) (out : Cpu) :=
  ∃ pre inv scale finish, trace = traceOf profile base c.cpu pre inv scale finish ∧
    Nonempty (Route c e pre inv scale finish out)

theorem paired {a b : FullCall profile base} {x : FullEnvironment profile base a.cpu}
    {y : FullEnvironment profile base b.cpu} {pre : List Event} {p q : Cpu}
    (shared : PublicCall a.toCall b.toCall) (left : Scheduled a.toCall (restrictEnv x) pre p)
    (right : Scheduled b.toCall (restrictEnv y) pre q) :
    ∃ trace l r, Native a x trace l ∧ Native b y trace r ∧ trace.length ≤ limit pre.length := by
  obtain ⟨u,first,h⟩ := left.safe.1.invert a.ready (restrictEnv x) pre.length a.invertTarget
  obtain ⟨u',first',h'⟩ := right.safe.1.invert b.ready (restrictEnv y) pre.length b.invertTarget
  let i : Inverting a.ready x u (pre.length + 3) := ⟨h,a.basis,a.inverse⟩
  let j : Inverting b.ready y u' (pre.length + 3) := ⟨h',b.basis,b.inverse⟩
  obtain ⟨v,v',inv,invA,invB,bi⟩ := i.pair j shared.stack
    (by simp only [shiftInput,shared.shift]) (by simp only [inverseSlot,table,shared.roots])
  obtain ⟨w,second,g⟩ := invA.enter_shift a.shiftTarget
  obtain ⟨w',second',g'⟩ := invB.enter_shift b.shiftTarget
  let k : Shifting a.ready (restrictEnv x) w (pre.length + 3 + inv.length + 4) := ⟨g,a.shift⟩
  let n : Shifting b.ready (restrictEnv y) w' (pre.length + 3 + inv.length + 4) := ⟨g',b.shift⟩
  obtain ⟨z,z',scale,scA,scB,bs⟩ := k.pair n shared.stack (by simp only [args,shared.destination,shared.roots])
  obtain ⟨l,ra⟩ := close left first i invA second k scA
  obtain ⟨r,rb⟩ := close right first' j invB second' n scB
  obtain ⟨p1,s1,l1,_⟩ := scA.returned k
  obtain ⟨p2,s2,l2,_⟩ := scB.returned n
  have obs : observations finishCode z = observations finishCode z' :=
    Crypto.Kzg.FrPow.X86_64.return_public 8#64 l1 l2 (p1.trans p2.symm)
      (s1.trans ((congrArg (· - 56#64) shared.stack).trans s2.symm))
  refine ⟨_,l,r,⟨pre,inv,scale,_,rfl,ra⟩,⟨pre,inv,scale,_,?_,rb⟩,?_⟩
  · simp only [traceOf,shared.stack,obs]
  · simp only [traceOf,List.length_append,observation_length]
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add (le_refl _) bi) 4) bs) finishCode.length

end Crypto.Kzg.Interpolate.X86_64
