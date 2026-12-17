import Proofs.KzgG1Fft.ARMControl
import Proofs.KzgG1Fft.ARMCallTrace
import Proofs.KzgG1Fft.ARMPublic
import Proofs.KzgG1Fft.Engine

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {s t : State} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

def offset : Boundary → Nat
  | .phase (.guard ..) => 64
  | .phase (.butterfly ..) => 72
  | .phase (.nextStage ..) => 220
  | .phase .done => 232
  | .args op _ => startPC op
  | .copy _ => 180
  | .latch _ => 208

structure Registers (r : Request) (f : Stack) (s : State) : Prop where
  live : s.status = .Running
  stack : s.sp = f.low
  vals : s.readReg64 .x19 = r.vals
  count : s.readReg64 .x20 = word r.n
  roots : s.readReg64 .x21 = r.table
  space : s.readReg64 .x22 = f.low

structure StageRegs (s : State) (d m : Nat) : Prop where
  depth : s.readReg64 .x23 = word (2^d)
  stride : s.readReg64 .x24 = word m

structure PairRegs (s : State) (d m j : Nat) : Prop extends StageRegs s d m where
  index : s.readReg64 .x25 = word j

structure Pointers (r : Request) (f : Stack) (s : State) (c : Cursor) (raw : Bool) : Prop where
  low : s.readReg64 .x26 = (if raw then word c.lo else (loSlot r c).base)
  high : s.readReg64 .x27 = (if raw then word c.hi else (hiSlot r c).base)

structure Selected (r : Request) (f : Stack) (s : State) (c : Cursor) (op : Site) : Prop where
  pair : PairRegs s c.d c.m c.j
  ptr : Pointers r f s c (op == .canonical || op == .mul)
  args : op = .canonical → s.readReg64 .x0 = (factor r c).base ∧ s.readReg64 .x1 = (scalar f).base

def track (r : Request) (f : Stack) (s : State) : Boundary → Prop
  | .phase (.guard d m) | .phase (.nextStage d m) => StageRegs s d m
  | .phase (.butterfly d m j) => PairRegs s d m j
  | .phase .done => True
  | .args op c => Selected r f s c op
  | .copy c => PairRegs s c.d c.m c.j ∧ Pointers r f s c false
  | .latch c => PairRegs s c.d c.m c.j

structure Mark (r : Request) (f : Stack) (base : Address) (s : State) (p : Boundary) : Prop where
  regs : Registers r f s
  pc : s.pc = base + word (offset p)
  data : track r f s p

structure Moved (r : Request) (f : Stack) (s t : State) (o a b i : Address) : Prop where
  regs : Registers r f t
  mem : t.mem = s.mem
  pc : t.pc = s.pc + o
  depth : t.readReg64 .x23 = a
  stride : t.readReg64 .x24 = b
  index : t.readReg64 .x25 = i

theorem motion {o a b i : Address} (g : Registers r f s)
    (h : Control s t o a b i) :
    Moved r f s t o a b i := by
  obtain ⟨l,sp,mem,pc,vals,count,roots,space,dep,mul,idx,_⟩ := h
  exact ⟨⟨l.trans g.live,sp.trans g.stack,vals.trans g.vals,count.trans g.count,
    roots.trans g.roots,space.trans g.space⟩,mem,pc,dep,mul,idx⟩

open Crypto.Kzg.Fft (word_nat div_word)
theorem word_nonzero (pos : 0 < m) (fit : m < 2^64) : word m ≠ 0#64 := by
  intro h
  have e := congrArg BitVec.toNat h
  rw [word_nat fit] at e
  exact (Nat.ne_of_gt pos) e

theorem word_double (d : Nat) : word (2^d) + word (2^d) = word (2^(d+1)) := by
  rw [pow_succ,Nat.mul_two,word,word,BitVec.ofNat_add]

theorem next_test (ok : r.Valid) (hc : c.Valid r.k) :
    (word c.j + 1#64 < word (r.n/2)) ↔ c.j+1 < 2^r.k/2 := by
  have fit : r.n/2 < 2^64 := by have := ok.fit;omega
  have inc : word c.j + 1#64 = word (c.j+1) := by rw [word,word,BitVec.ofNat_add]
  rw [inc,BitVec.lt_def,word_nat fit,word_nat (hc.bound ok.bound)]; rfl

theorem advance_mark (h : Mark r f base s (.phase (.nextStage d m))) (fit : m < 2^64) :
    Mark r f base (runDecoded stageNext s) (.phase (.guard (d+1) (m/2))) ∧ (runDecoded stageNext s).mem = s.mem := by
  have u := motion h.regs (stageNext_effect s)
  have g : StageRegs s d m := h.data
  refine ⟨⟨u.regs,?_,show StageRegs _ _ _ from ⟨?_,?_⟩⟩,u.mem⟩
  · rw [u.pc,h.pc,BitVec.add_assoc];apply congrArg (base + ·); simp only [offset,word]; decide +kernel
  · rw [u.depth,g.depth,word_double]
  · rw [u.stride,g.stride,div_word fit];rfl

theorem finish_mark (h : Mark r f base s (.phase (.guard r.k 0))) :
    Mark r f base (runDecoded stageGuard s) (.phase .done) ∧ (runDecoded stageGuard s).mem = s.mem := by
  have u := motion h.regs (stageGuard_effect s)
  have g : StageRegs s r.k 0 := h.data
  refine ⟨⟨u.regs,?_,True.intro⟩,u.mem⟩
  rw [u.pc,g.stride,if_pos rfl,h.pc,BitVec.add_assoc];rfl

theorem reset_mark (h : Mark r f base s (.phase (.guard d m))) (pos : 0 < m) (fit : m < 2^64) :
    let t := runDecoded stageGuard s
    Registers r f t ∧ t.pc = base + 68#64 ∧ t.mem = s.mem ∧
    Mark r f base (runDecoded reset t) (.phase (.butterfly d m 0)) ∧ (runDecoded reset t).mem = t.mem := by
  have u := motion h.regs (stageGuard_effect s)
  have g : StageRegs s d m := h.data
  have p : (runDecoded stageGuard s).pc = base + 68#64 := by
    rw [u.pc,g.stride,if_neg (word_nonzero pos fit),h.pc,BitVec.add_assoc];rfl
  have v := motion u.regs (reset_effect _)
  refine ⟨u.regs,p,u.mem,⟨v.regs,?_,show PairRegs _ _ _ _ from ⟨⟨?_,?_⟩,v.index⟩⟩,v.mem⟩
  · rw [v.pc,p,BitVec.add_assoc];rfl
  · rw [v.depth,u.depth,g.depth]
  · rw [v.stride,u.stride,g.stride]

theorem pair_mark (h : Mark r f base s (.latch c)) (ok : r.Valid) (hc : c.Valid r.k) :
    Mark r f base (runDecoded pairNext s) (.phase (nextPair r.k c.d c.m c.j)) ∧ (runDecoded pairNext s).mem = s.mem := by
  have u := motion h.regs (pairNext_effect s)
  have g : PairRegs s c.d c.m c.j := h.data
  have step : (runDecoded pairNext s).pc = base + word (offset (.phase (nextPair r.k c.d c.m c.j))) := by
    have fit : r.n < 2^64 := by have := ok.fit;omega
    rw [u.pc,g.index,h.regs.count,div_word fit,pow_one,h.pc,BitVec.add_assoc]
    have test := next_test ok hc
    by_cases cond : c.j+1 < 2^r.k/2
    · rw [if_pos (test.mpr cond),nextPair,if_pos cond]
      apply congrArg (base + ·)
      simp only [offset,word]
      decide +kernel
    · rw [if_neg (mt test.mp cond),nextPair,if_neg cond]
      apply congrArg (base + ·)
      simp only [offset,word]
      decide +kernel
  have st : StageRegs (runDecoded pairNext s) c.d c.m :=
    ⟨u.depth.trans g.depth,u.stride.trans g.stride⟩
  refine ⟨⟨u.regs,step,?_⟩,u.mem⟩
  unfold nextPair
  split
  · exact show PairRegs _ _ _ _ from ⟨st,by rw [u.index,g.index,word,word,BitVec.ofNat_add]⟩
  · exact st

#print axioms pair_mark

end Crypto.Kzg.G1Fft.ARM64
