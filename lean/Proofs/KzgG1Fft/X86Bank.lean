import Proofs.KzgG1Fft.X86Control
import Proofs.KzgG1Fft.X86CallTrace
import Proofs.KzgG1Fft.X86Public
import Proofs.KzgG1Fft.Engine

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

variable {s t : Cpu} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

def offset : Boundary → Nat
  | .phase (.guard ..) => 50
  | .phase (.butterfly ..) => 62
  | .phase (.nextStage ..) => 265
  | .phase .done => 276
  | .args op _ => startPC op
  | .copy _ => 221
  | .latch _ => 252

structure Registers (r : Request) (f : Stack) (s : Cpu) : Prop where
  live : s.ms = none
  stack : s.regs.get .rsp = f.low
  vals : s.regs.get .rbx = r.vals
  count : s.regs.get .rbp = word (r.n / 2)
  roots : s.regs.get .r12 = r.table
  space : bias f = 16

structure StageRegs (s : Cpu) (d m : Nat) : Prop where
  depth : s.regs.get .r14 = word (2^d)
  stride : s.regs.get .r15 = word m

structure PairRegs (s : Cpu) (d m j : Nat) : Prop extends StageRegs s d m where
  index : s.regs.get .r13 = word j

structure Pointers (r : Request) (f : Stack) (s : Cpu) (c : Cursor) (raw : Bool) : Prop where
  low : s.mem.readSize .q f.low = (loSlot r c).base
  high : s.mem.readSize .q (f.low + 8#64) = (hiSlot r c).base

structure Selected (r : Request) (f : Stack) (s : Cpu) (c : Cursor) (op : Site) : Prop where
  pair : PairRegs s c.d c.m c.j
  ptr : Pointers r f s c (op == .canonical || op == .mul)
  args : op = .canonical → s.regs.get .rdi = (factor r c).base ∧ s.regs.get .rsi = (scalar f).base

def track (r : Request) (f : Stack) (s : Cpu) : Boundary → Prop
  | .phase (.guard d m) | .phase (.nextStage d m) => StageRegs s d m
  | .phase (.butterfly d m j) => PairRegs s d m j
  | .phase .done => True
  | .args op c => Selected r f s c op
  | .copy c => PairRegs s c.d c.m c.j ∧ Pointers r f s c false
  | .latch c => PairRegs s c.d c.m c.j

structure Mark (r : Request) (f : Stack) (base : Address) (s : Cpu) (p : Boundary) : Prop where
  regs : Registers r f s
  pc : s.rip = base + word (offset p)
  data : track r f s p

structure Moved (r : Request) (f : Stack) (s t : Cpu) (o a b i : Address) : Prop where
  regs : Registers r f t
  mem : t.mem = s.mem
  pc : t.rip = s.rip + o
  depth : t.regs.get .r14 = a
  stride : t.regs.get .r15 = b
  index : t.regs.get .r13 = i

theorem motion {o a b i : Address} (g : Registers r f s)
    (h : Control s t o a b i (s.regs.get .rbp)) :
    Moved r f s t o a b i := by
  obtain ⟨l,mem,pc,sp,vals,count,roots,idx,dep,mul⟩ := h
  exact ⟨⟨l,sp.trans g.stack,vals.trans g.vals,count.trans g.count,
    roots.trans g.roots,g.space⟩,mem,pc,dep,mul,idx⟩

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

theorem advance_mark (h : Mark r f base s (.phase (.nextStage d m))) (fit : m < 2^64)
    (target : canonical (base + 50#64) = true) :
    Mark r f base (execute stageNext s) (.phase (.guard (d+1) (m/2))) ∧ (execute stageNext s).mem = s.mem := by
  have u := motion h.regs (stageNext_effect s h.regs.live (by rw [h.pc,BitVec.add_assoc];simp only [offset,word];rw [show (265#64 + (-215#64)) = 50#64 by decide +kernel];exact target))
  have g : StageRegs s d m := h.data
  refine ⟨⟨u.regs,?_,show StageRegs _ _ _ from ⟨?_,?_⟩⟩,u.mem⟩
  · rw [u.pc,h.pc,BitVec.add_assoc];apply congrArg (base + ·); simp only [offset,word]; decide +kernel
  · rw [u.depth,g.depth,word_double]
  · rw [u.stride,g.stride,div_word fit];rfl

theorem finish_mark (h : Mark r f base s (.phase (.guard r.k 0)))
    (target : canonical (base + 276#64) = true) :
    Mark r f base (execute stageGuard s) (.phase .done) ∧ (execute stageGuard s).mem = s.mem := by
  have u := motion h.regs (stageGuard_effect s h.regs.live (by rw [h.pc,BitVec.add_assoc];simp only [offset,word];rw [show (50#64 + 226#64) = 276#64 by decide +kernel];exact target))
  have g : StageRegs s r.k 0 := h.data
  refine ⟨⟨u.regs,?_,True.intro⟩,u.mem⟩
  rw [u.pc,g.stride,if_pos rfl,h.pc,BitVec.add_assoc];rfl

theorem reset_mark (h : Mark r f base s (.phase (.guard d m))) (pos : 0 < m) (fit : m < 2^64)
    (target : canonical (base + 276#64) = true) :
    let t := execute stageGuard s
    Registers r f t ∧ t.rip = base + 59#64 ∧ t.mem = s.mem ∧
    Mark r f base (execute reset t) (.phase (.butterfly d m 0)) ∧ (execute reset t).mem = t.mem := by
  have u := motion h.regs (stageGuard_effect s h.regs.live (by rw [h.pc,BitVec.add_assoc];simp only [offset,word];rw [show (50#64 + 226#64) = 276#64 by decide +kernel];exact target))
  have g : StageRegs s d m := h.data
  have p : (execute stageGuard s).rip = base + 59#64 := by
    rw [u.pc,g.stride,if_neg (word_nonzero pos fit),h.pc,BitVec.add_assoc];rfl
  have v := motion u.regs (reset_effect _ u.regs.live)
  refine ⟨u.regs,p,u.mem,⟨v.regs,?_,show PairRegs _ _ _ _ from ⟨⟨?_,?_⟩,v.index⟩⟩,v.mem⟩
  · rw [v.pc,p,BitVec.add_assoc];rfl
  · rw [v.depth,u.depth,g.depth]
  · rw [v.stride,u.stride,g.stride]

theorem pair_mark (h : Mark r f base s (.latch c)) (ok : r.Valid) (hc : c.Valid r.k)
    (target : canonical (base + 62#64) = true) :
    Mark r f base (execute pairNext s) (.phase (nextPair r.k c.d c.m c.j)) ∧ (execute pairNext s).mem = s.mem := by
  have u := motion h.regs (pairNext_effect s h.regs.live (by rw [h.pc,BitVec.add_assoc];simp only [offset,word];rw [show (252#64 + (-190#64)) = 62#64 by decide +kernel];exact target))
  have g : PairRegs s c.d c.m c.j := h.data
  have step : (execute pairNext s).rip = base + word (offset (.phase (nextPair r.k c.d c.m c.j))) := by
    have fit : r.n < 2^64 := by have := ok.fit;omega
    rw [u.pc,g.index,h.regs.count,h.pc,BitVec.add_assoc]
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
  have st : StageRegs (execute pairNext s) c.d c.m :=
    ⟨u.depth.trans g.depth,u.stride.trans g.stride⟩
  refine ⟨⟨u.regs,step,?_⟩,u.mem⟩
  unfold nextPair
  split
  · exact show PairRegs _ _ _ _ from ⟨st,by rw [u.index,g.index,word,word,BitVec.ofNat_add]⟩
  · exact st

#print axioms pair_mark

end Crypto.Kzg.G1Fft.X86_64
