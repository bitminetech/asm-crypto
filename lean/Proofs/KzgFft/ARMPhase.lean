import Proofs.KzgFft.ARMStep
import Proofs.KzgFft.ARMControl
import Proofs.KzgFft.ARMDirection
import Proofs.KzgBatchInverse.Zero

set_option autoImplicit false
namespace Crypto.Kzg.Fft.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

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
  | .phase (.guard ..) => 64
  | .phase (.butterfly ..) => 72
  | .phase (.nextStage ..) => 224
  | .phase .mode => 236
  | .phase (.normalize _) => 284
  | .phase .done => 332
  | .args op _ => startPC op
  | .copy _ => 184
  | .latch _ => 212
  | .initialize => 280
  | .scaleCopy _ => 300
  | .scaleLatch _ => 320

structure StageRegs (s : State) (d m : Nat) : Prop where
  depth : s.readReg64 .x23 = BitVec.ofNat 64 d
  stride : s.readReg64 .x24 = BitVec.ofNat 64 m
  fits : m < 2^64

structure PairRegs (s : State) (d m j : Nat) : Prop extends StageRegs s d m where
  index : s.readReg64 .x25 = BitVec.ofNat 64 j

structure LocatedPair (c : Context) (s : State) (z : Cursor) : Prop extends PairRegs s z.d z.m z.j where
  lo : s.readReg64 .x26 = BitVec.ofNat 64 (low (2^z.d) z.j)
  hi : s.readReg64 .x27 = BitVec.ofNat 64 (high (2^z.d) z.j)

def Factor (c : Context) (s : State) :=
  residue (view s) (acc c.frame).base = encodeValue (scale c.req.k)

def track (c : Context) (s : State) : Boundary → Prop
  | .phase (.guard d m) | .phase (.nextStage d m) => StageRegs s d m
  | .phase (.butterfly d m j) => PairRegs s d m j
  | .phase .mode => s.readReg64 .x23 = BitVec.ofNat 64 c.req.k
  | .phase (.normalize j) => s.readReg64 .x25 = BitVec.ofNat 64 j ∧ Factor c s
  | .args .mul z => LocatedPair c s z ∧ s.readReg64 .x12 = BitVec.ofNat 64 (z.inputs c.req .mul).root
  | .args .add z | .args .sub z | .copy z => LocatedPair c s z
  | .latch z => PairRegs s z.d z.m z.j
  | .scaleCopy j | .scaleLatch j => s.readReg64 .x25 = BitVec.ofNat 64 j
  | _ => True

structure At (c : Context) (s : State) (p : Boundary) : Prop where
  running : Running c s
  pc : s.pc = c.base + BitVec.ofNat 64 (offset p)
  data : track c s p

variable {c : Context} {z : Cursor} {op : Field} {p : Boundary} {s t : State} {x y : Fr}
  {es : List (InstructionObservation)}
theorem last_word (c : Context) : (acc c.frame).base = c.frame.low + 32#64 := by
  unfold acc
  rw [show c.frame.caller - c.frame.saved - 32 = 32 from rfl]

theorem At.before (h : At c s (beforeCall op z)) : Before c s (z.inputs c.req op) op := by
  refine ⟨h.running,?_,?_⟩
  · rw [h.pc]
    cases op <;> rfl
  have g := h.running.regs
  have p := h.data
  cases op
  case mul =>
    obtain ⟨l,r⟩ := (show LocatedPair c s z ∧ s.readReg64 .x12 = BitVec.ofNat 64 (z.inputs c.req .mul).root from p)
    simp only [Cursor.inputs,coords,pair] at r
    have lword := l.lo
    have hword := l.hi
    simp only [Parameters,first,second,third,Field.left,Field.right,Field.dest,Cursor.inputs,
      scaleCoords,coords,pair,g.stack,g.vals,g.roots,scaled,slot,regionSlice,Request.state,Request.roots,
      temp,Stack.product,last_word,r,hword]
    all_goals refine ⟨?_,?_,?_⟩
    all_goals first | exact True.intro | exact BitVec.add_comm _ _ | rfl
  case add | sub =>
    have l : LocatedPair c s z := p
    have lword := l.lo
    have hword := l.hi
    simp only [Parameters,first,second,third,Field.left,Field.right,Field.dest,Cursor.inputs,
      scaleCoords,coords,pair,g.stack,g.vals,g.roots,scaled,slot,regionSlice,Request.state,Request.roots,
      temp,Stack.product,last_word,lword,hword]
    all_goals refine ⟨?_,?_,?_⟩
    all_goals first | exact True.intro | exact BitVec.add_comm _ _ | rfl
  case double =>
    simp only [Parameters,first,second,third,Field.left,Field.right,Field.dest,Cursor.inputs,
      scaleCoords,coords,pair,g.stack,g.vals,g.roots,scaled,slot,regionSlice,Request.state,Request.roots,
      temp,Stack.product,last_word]
    all_goals refine ⟨?_,?_,?_⟩
    all_goals first | exact True.intro | exact BitVec.add_comm _ _ | rfl
  case scale =>
    have idx : s.readReg64 .x25 = BitVec.ofNat 64 z.j := (show s.readReg64 .x25 = BitVec.ofNat 64 z.j ∧ Factor c s from p).1
    simp only [Parameters,first,second,third,Field.left,Field.right,Field.dest,Cursor.inputs,
      scaleCoords,coords,pair,g.stack,g.vals,g.roots,scaled,slot,regionSlice,Request.state,Request.roots,
      temp,Stack.product,last_word,idx]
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
    exact ⟨⟨⟨h.kept.depth.trans l.depth,h.kept.stride.trans l.stride,l.fits⟩,
      h.kept.index.trans l.index⟩,h.kept.low.trans l.lo,h.kept.high.trans l.hi⟩
  cases op <;> simp only [beforeCall,afterCall,track] at p ⊢
  · exact moved p.1
  · exact moved p
  · exact moved p
  · exact h.kept.index.trans p.1

#print axioms At.before
#print axioms Step.after
end Crypto.Kzg.Fft.ARM64
