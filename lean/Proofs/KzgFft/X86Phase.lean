import Proofs.KzgFft.X86Locals
import Proofs.KzgFft.X86Control
import Proofs.KzgFft.X86Direction
import Proofs.KzgBatchInverse.Zero

set_option autoImplicit false
namespace Crypto.Kzg.Fft.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 380000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)


open Crypto.HMACSHA256 (regionSlice)
open Crypto.Kzg.BatchInverse (scaled)
open Crypto.Kzg.FrInverse (encodeValue)
set_option linter.unusedSimpArgs false

def offset : Boundary → Nat
  | .phase (.guard ..) => 47
  | .phase (.butterfly ..) => 65
  | .phase (.nextStage ..) => 286
  | .phase .mode => 298
  | .phase (.normalize _) => 365
  | .phase .done => 442
  | .args op _ => startPC op
  | .copy _ => 217
  | .latch _ => 257
  | .initialize => 362
  | .scaleCopy _ => 389
  | .scaleLatch _ => 433

structure StageRegs (s : Cpu) (d m : Nat) : Prop where
  depth : s.regs.get .r14 = BitVec.ofNat 64 d
  stride : s.regs.get .r15 = BitVec.ofNat 64 m
  fits : m < 2^64

structure PairRegs (s : Cpu) (d m j : Nat) : Prop extends StageRegs s d m where
  index : localWord s 32 = BitVec.ofNat 64 j

structure LocatedPair (c : Context) (s : Cpu) (z : Cursor) : Prop extends PairRegs s z.d z.m z.j where
  lo : localWord s 40 = (slot c.req.state (low (2^z.d) z.j)).base
  hi : localWord s 48 = (slot c.req.state (high (2^z.d) z.j)).base

def Factor (c : Context) (s : Cpu) :=
  residue (view s) (acc c.frame).base = encodeValue (scale c.req.k)

def track (c : Context) (s : Cpu) : Boundary → Prop
  | .phase (.guard d m) | .phase (.nextStage d m) => StageRegs s d m
  | .phase (.butterfly d m j) => PairRegs s d m j
  | .phase .mode => s.regs.get .r14 = BitVec.ofNat 64 c.req.k
  | .phase (.normalize j) => s.regs.get .r14 = BitVec.ofNat 64 j ∧ Factor c s
  | .args .mul z => LocatedPair c s z ∧ s.regs.get .rax = BitVec.ofNat 64 (z.inputs c.req .mul).root
  | .args .add z | .args .sub z | .copy z => LocatedPair c s z
  | .latch z => PairRegs s z.d z.m z.j
  | .scaleCopy j | .scaleLatch j => s.regs.get .r14 = BitVec.ofNat 64 j
  | _ => True

structure At (c : Context) (s : Cpu) (p : Boundary) : Prop where
  running : Running c s
  pc : s.rip = c.base + BitVec.ofNat 64 (offset p)
  data : track c s p

variable {c : Context} {z : Cursor} {op : Field} {p : Boundary} {s t : Cpu} {x y : Fr}
  {es : List (Event)}
theorem last_word (c : Context) : (acc c.frame).base = c.frame.low + 56#64 := by
  unfold acc
  rw [show c.frame.caller - c.frame.saved - 32 = 56 from rfl]

theorem At.before (h : At c s (beforeCall op z)) : Before c s (z.inputs c.req op) op := by
  refine ⟨h.running,?_,?_⟩
  · rw [h.pc]
    cases op <;> rfl
  have g := h.running.regs
  have p := h.data
  cases op
  case mul =>
    obtain ⟨l,r⟩ := (show LocatedPair c s z ∧ s.regs.get .rax = BitVec.ofNat 64 (z.inputs c.req .mul).root from p)
    simp only [Cursor.inputs,coords,pair] at r
    have lword := l.lo
    have hword := l.hi
    unfold localWord at hword
    rw [g.stack] at hword
    change s.mem.readSize .q (c.frame.low + 48#64) = _ at hword
    simp only [Parameters,first,second,third,Field.left,Field.right,Field.dest,Cursor.inputs,
      scaleCoords,coords,pair,scaled,slot,regionSlice,Request.state,Request.roots,
      temp,Stack.product,last_word,r,hword,g.stack,g.vals,g.roots]
    all_goals refine ⟨?_,?_,?_⟩
    all_goals first | exact True.intro | exact BitVec.add_comm _ _ | rfl
  case add | sub =>
    have l : LocatedPair c s z := p
    have lword := l.lo
    have hword := l.hi
    unfold localWord at hword
    rw [g.stack] at hword
    change s.mem.readSize .q (c.frame.low + 48#64) = _ at hword
    unfold localWord at lword
    rw [g.stack] at lword
    change s.mem.readSize .q (c.frame.low + 40#64) = _ at lword
    simp only [Parameters,first,second,third,Field.left,Field.right,Field.dest,Cursor.inputs,
      scaleCoords,coords,pair,scaled,slot,regionSlice,Request.state,Request.roots,
      temp,Stack.product,last_word,lword,hword,g.stack,g.vals,g.roots]
    all_goals refine ⟨?_,?_,?_⟩
    all_goals first | exact True.intro | exact BitVec.add_comm _ _ | rfl
  case double =>
    simp only [Parameters,first,second,third,Field.left,Field.right,Field.dest,Cursor.inputs,
      scaleCoords,coords,pair,scaled,slot,regionSlice,Request.state,Request.roots,
      temp,Stack.product,last_word,g.stack]
    all_goals refine ⟨?_,?_,?_⟩
    all_goals first | exact True.intro | exact BitVec.add_comm _ _ | rfl
  case scale =>
    have idx : s.regs.get .r14 = BitVec.ofNat 64 z.j := (show s.regs.get .r14 = BitVec.ofNat 64 z.j ∧ Factor c s from p).1
    simp only [Parameters,first,second,third,Field.left,Field.right,Field.dest,Cursor.inputs,
      scaleCoords,coords,pair,scaled,slot,regionSlice,Request.state,Request.roots,
      temp,Stack.product,last_word,idx,g.stack,g.vals,g.roots]
    all_goals refine ⟨?_,?_,?_⟩
    all_goals first | exact True.intro | exact BitVec.add_comm _ _ | rfl

theorem Step.after (h : Step c s t (z.inputs c.req op) op x y es)
    (legal : op.Legal (z.inputs c.req op) c.req.n)
    (start : At c s (beforeCall op z)) : At c t (afterCall op z) := by
  refine ⟨h.running,?_,?_⟩
  · rw [h.pc]
    cases op <;> rfl
  have p := start.data
  have moved : LocatedPair c s z → LocatedPair c t z := by
    intro l
    have layout := h.running.active.ready.layout
    have keep (d : Nat) (a : 32 ≤ d) (b : d ≤ 48) :=
      (space layout a b).field layout legal start.running.regs h.running.regs h.effect
    exact ⟨⟨⟨h.kept.depth.trans l.depth,h.kept.stride.trans l.stride,l.fits⟩,
      (keep 32 (by decide) (by decide)).trans l.index⟩,
      (keep 40 (by decide) (by decide)).trans l.lo,(keep 48 (by decide) (by decide)).trans l.hi⟩
  cases op <;> simp only [beforeCall,afterCall,track] at p ⊢
  · exact moved p.1
  · exact moved p
  · exact moved p
  · exact h.kept.depth.trans p.1

#print axioms At.before
#print axioms Step.after
end Crypto.Kzg.Fft.X86_64
