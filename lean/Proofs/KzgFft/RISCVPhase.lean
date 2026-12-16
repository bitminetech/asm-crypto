import Proofs.KzgFft.RISCVStep
import Proofs.KzgFft.RISCVControl
import Proofs.KzgFft.RISCVDirection
import Proofs.KzgBatchInverse.Zero

set_option autoImplicit false
namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.Kzg.Fft.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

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
  | .phase (.guard ..) => 58
  | .phase (.butterfly ..) => 64
  | .phase (.nextStage ..) => 210
  | .phase .mode => 218
  | .phase (.normalize _) => 256
  | .phase .done => 306
  | .args op _ => startPC op
  | .copy _ => 168
  | .latch _ => 200
  | .initialize => 254
  | .scaleCopy _ => 270
  | .scaleLatch _ => 300

structure StageRegs (s : CPU) (d m : Nat) : Prop where
  depth : s.reg 21#5 = BitVec.ofNat 64 d
  stride : s.reg 22#5 = BitVec.ofNat 64 m
  fits : m < 2^64

structure PairRegs (s : CPU) (d m j : Nat) : Prop extends StageRegs s d m where
  index : s.reg 23#5 = BitVec.ofNat 64 j

structure LocatedPair (c : Context) (s : CPU) (z : Cursor) : Prop extends PairRegs s z.d z.m z.j where
  lo : s.reg 24#5 = BitVec.ofNat 64 (low (2^z.d) z.j)
  hi : s.reg 25#5 = BitVec.ofNat 64 (high (2^z.d) z.j)

def Factor (c : Context) (s : CPU) :=
  residue (view s) (acc c.frame).base = encodeValue (scale c.req.k)

def track (c : Context) (s : CPU) : Boundary → Prop
  | .phase (.guard d m) | .phase (.nextStage d m) => StageRegs s d m
  | .phase (.butterfly d m j) => PairRegs s d m j
  | .phase .mode => s.reg 21#5 = BitVec.ofNat 64 c.req.k
  | .phase (.normalize j) => s.reg 23#5 = BitVec.ofNat 64 j ∧ Factor c s
  | .args .mul z => LocatedPair c s z ∧ s.reg 29#5 = BitVec.ofNat 64 (z.inputs c.req .mul).root
  | .args .add z | .args .sub z | .copy z => LocatedPair c s z
  | .latch z => PairRegs s z.d z.m z.j
  | .scaleCopy j | .scaleLatch j => s.reg 23#5 = BitVec.ofNat 64 j
  | _ => True

structure At (c : Context) (s : CPU) (p : Boundary) : Prop where
  running : Running c s
  pc : s.pc = c.base + BitVec.ofNat 64 (offset p)
  data : track c s p

variable {c : Context} {z : Cursor} {op : Field} {p : Boundary} {s t : CPU} {x y : Fr}
  {es : List (List Access)}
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
    obtain ⟨l,r⟩ := (show LocatedPair c s z ∧ s.reg 29#5 = BitVec.ofNat 64 (z.inputs c.req .mul).root from p)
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
    have idx : s.reg 23#5 = BitVec.ofNat 64 z.j := (show s.reg 23#5 = BitVec.ofNat 64 z.j ∧ Factor c s from p).1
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
end Crypto.Kzg.Fft.RISCV64
