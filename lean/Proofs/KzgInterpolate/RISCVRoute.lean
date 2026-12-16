import Proofs.KzgInterpolate.RISCVFinish
import Proofs.HMACSHA256.BorrowedNative
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000
namespace Crypto.Kzg.Interpolate.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Width Access memoryEvent MemorySchedule)
open Crypto.RISCV64.SailPort (Machine StateAgrees ScalarBoard SystemRegistersAgree)
open Crypto.Kzg.Domain.Qualified.Borrowing (read_byte_of_cell write_byte_of_cell)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
attribute [local irreducible] Crypto.Kzg.FrPow.RISCV64.serial

open Crypto.HMACSHA256.RISCV64 (epilogueEvents)

structure FullCall (base : Addr) extends Call base where
  basis : Basis base cpu
  inverse : InverseImage base cpu
  shift : ShiftImage base cpu

def exitTrace (base : Addr) (s : CPU) := epilogueEvents .key (base + 130#64) (s.reg 2#5 - 112#64)

def traceOf (base : Addr) (s : CPU) (pre inv scale : List (List Access)) :=
  pre ++ invertTrace base ++ inv ++ shiftTrace base ++ scale ++ exitTrace base s

structure Route {base : Addr} (c : FullCall base) (e : FullEnvironment base c.cpu)
    (pre inv scale : List (List Access)) (out : CPU) where
  mid : CPU
  u : CPU
  v : CPU
  w : CPU
  z : CPU
  m : Machine
  i : Machine
  j : Machine
  k : Machine
  l : Machine
  final : Machine
  early : Scheduled c.toCall e.toEnvironment pre mid
  sail : SailExecution c.toCall e.toEnvironment pre m mid
  stable : SystemRegistersAgree e.machine m
  first : Transition c.ready e.toEnvironment pre.length m mid (invertTrace base) i u
  a : Inverting c.ready e u (pre.length + 5) i
  inverse : a.Run inv j v
  second : Transition c.ready e.toEnvironment (pre.length + 5 + inv.length) j v (shiftTrace base) k w
  b : Shifting c.ready e.toEnvironment w (pre.length + 5 + inv.length + 7) k
  shift : b.Run scale l z
  last : FinishRun (env := e.toEnvironment) (start := pre.length + 5 + inv.length + 7 + scale.length)
    (mBit := l) (reversed := z) (exitTrace base c.cpu) final out

variable {base : Addr} {c : FullCall base} {e : FullEnvironment base c.cpu}

theorem close {pre inv scale : List (List Access)} {mid u v w z : CPU} {m i j k l : Machine}
    (early : Scheduled c.toCall e.toEnvironment pre mid)
    (sail : SailExecution c.toCall e.toEnvironment pre m mid)
    (stable : SystemRegistersAgree e.machine m)
    (first : Transition c.ready e.toEnvironment pre.length m mid (invertTrace base) i u)
    (a : Inverting c.ready e u (pre.length + 5) i) (inverse : a.Run inv j v)
    (second : Transition c.ready e.toEnvironment (pre.length + 5 + inv.length) j v (shiftTrace base) k w)
    (b : Shifting c.ready e.toEnvironment w (pre.length + 5 + inv.length + 7) k)
    (shift : b.Run scale l z) :
    ∃ out, Nonempty (Route c e pre inv scale out) := by
  have kept (p : Addr) (h : (saves c.cpu).Contains p) : w.mem.cells p = mid.mem.cells p := by
    have held : (scope base c.cpu).protected p := .inr (.inl (c.ready.saves_inside _ h))
    exact (second.cells p held).trans ((inverse.saved a h).trans (first.cells p held))
  obtain ⟨obs,final,out,last⟩ := shift.finish b shift.state (b.board.of_system shift.system)
    (fun p hit => (second.cells p (.inl (static_held hit))).trans (inverse.fixed a hit))
    kept early.safe.1.saved (fun p hit => early.safe.1.read p (.inr (.inl (c.ready.saves_inside p hit)))
      (c.ready.stackRead p (c.ready.saves_inside p hit)))
  have same := last.tracePublic
  subst obs
  exact ⟨out,⟨⟨mid,u,v,w,z,m,i,j,k,l,final,early,sail,stable,first,a,inverse,second,b,shift,last⟩⟩⟩

def limit (n : Nat) := n + 5 + FrPow.RISCV64.Inverse.stepBound + 7 + ShiftVals.RISCV64.stepBound 64 + 15

def Native {base : Addr} (c : FullCall base) (e : FullEnvironment base c.cpu) (trace : List (List Access)) (out : CPU) :=
  ∃ pre inv scale, trace = traceOf base c.cpu pre inv scale ∧ Nonempty (Route c e pre inv scale out)

theorem paired {a b : FullCall base} {x : FullEnvironment base a.cpu} {y : FullEnvironment base b.cpu}
    {pre : List (List Access)} {p q : CPU}
    (shared : PublicCall a.toCall b.toCall) (left : Scheduled a.toCall x.toEnvironment pre p)
    (right : Scheduled b.toCall y.toEnvironment pre q) :
    ∃ trace l r, Native a x trace l ∧ Native b y trace r ∧ trace.length ≤ limit pre.length := by
  obtain ⟨m,sail,alive,stable⟩ := left.positive
  obtain ⟨m',sail',alive',stable'⟩ := right.positive
  obtain ⟨i,u,first,h⟩ := left.safe.1.invert a.ready x.toEnvironment pre.length (x.board.of_system stable) alive
  obtain ⟨i',u',first',h'⟩ := right.safe.1.invert b.ready y.toEnvironment pre.length (y.board.of_system stable') alive'
  let invL : Inverting a.ready x u (pre.length + 5) i :=
    ⟨h,a.basis,a.inverse,x.board.of_system (stable.trans first.system),first.alive⟩
  let invR : Inverting b.ready y u' (pre.length + 5) i' :=
    ⟨h',b.basis,b.inverse,y.board.of_system (stable'.trans first'.system),first'.alive⟩
  obtain ⟨j,j',v,v',inv,invA,invB,bi⟩ := invL.pair invR shared.stack
    (by simp only [shiftInput,shared.shift]) (by simp only [inverseSlot,table,shared.roots])
  obtain ⟨k,w,second,g⟩ := invA.enter_shift
  obtain ⟨k',w',second',g'⟩ := invB.enter_shift
  let scL : Shifting a.ready x.toEnvironment w (pre.length + 5 + inv.length + 7) k :=
    ⟨g,a.shift,invL.board.of_system (invA.system.trans second.system),second.alive⟩
  let scR : Shifting b.ready y.toEnvironment w' (pre.length + 5 + inv.length + 7) k' :=
    ⟨g',b.shift,invR.board.of_system (invB.system.trans second'.system),second'.alive⟩
  obtain ⟨z,z',l,l',scale,scA,scB,bs⟩ := scL.pair scR shared.stack (by simp only [args,shared.destination,shared.roots])
  obtain ⟨out,ra⟩ := close left sail stable first invL invA second scL scA
  obtain ⟨out',rb⟩ := close right sail' stable' first' invR invB second' scR scB
  refine ⟨_,out,out',⟨pre,inv,scale,rfl,ra⟩,⟨pre,inv,scale,?_,rb⟩,?_⟩
  · simp only [traceOf,exitTrace,shared.stack]
  · simp only [traceOf,List.length_append]
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add (le_refl _) bi) 7) bs) 15

end Crypto.Kzg.Interpolate.RISCV64
