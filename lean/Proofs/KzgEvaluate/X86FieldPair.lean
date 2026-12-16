import Proofs.KzgEvaluate.X86Raw

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

structure Public (c d : Context) : Prop where
  base : c.base = d.base
  stack : c.frame = d.frame
  req : c.req = d.req
  adx : c.adx = d.adx

variable {c d : Context} {s t : Cpu} {i : Nat} {op : Field} {x y x' y' : Fr}

theorem AtField.agree (h : AtField c s i op) (g : AtField d t i op) (same : Public c d) :
    Agreement s t := by
  constructor
  · rw [h.stack,g.stack,same.stack]
  · rw [h.left,g.left,same.stack,same.req]
  · rw [h.right,g.right,same.stack,same.req]
  · rw [h.dest,g.dest,same.stack,same.req]

structure Called (c : Context) (s t : Cpu) (i : Nat) (op : Field) (x y : Fr)
    (es : List (Event)) : Prop where
  path : c.Path s es t
  returned : ChildReturn s t
  effect : Applied c.req c.frame i op (view s) (view t) x y

theorem AtField.leaf (h : AtField c s i op) (a : Inputs c.req c.frame i op (view s) x y)
    (res : LeafResult op.referenceBytes (view s) (view t)
      (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rdx)) :
    Applied c.req c.frame i op (view s) (view t) x y := by
  rw [h.left,h.right,h.dest] at res
  have eq : (Region.mk (op.dest c.req c.frame i).base 32) = op.dest c.req c.frame i := by
    cases op <;> rfl
  have stable := res.stable
  rw [eq] at stable
  exact a.apply (fun p _ => stable p) res.value

theorem AtField.product (h : AtField c s i op) (a : Inputs c.req c.frame i op (view s) x y)
    (v : op.value x y = x*y)
    (pc : s.rip = c.mul) :
    let z := Multiply.call (h.multiply pc) h.blocks y (h.inputs a).2
    let out := Crypto.ChaCha20.X86_64.execute FrMul.X86_64.program z.cpu
    ChildReturn s out ∧ Applied c.req c.frame i op (view s) (view out) x y := by
  refine ⟨Multiply.returned (Multiply.call (h.multiply pc) h.blocks y (h.inputs a).2),?_⟩
  have eq : FrMul.X86_64.resultRegion s = op.dest c.req c.frame i := by
    change Region.mk (s.regs.get .rdx) 32 = _
    rw [h.dest]
    cases op <;> rfl
  unfold Applied
  rw [v,← eq]
  exact Multiply.writes (h.multiply pc) h.blocks x y (h.inputs a).1 (h.inputs a).2

def fieldCost : Field → Nat
  | .add => Add.cost
  | .sub | .minus => Sub.cost
  | .scale | .weight | .factor | .finish => Multiply.cost

theorem field_pair (h : AtField c s i op) (g : AtField d t i op) (same : Public c d)
    (a : Inputs c.req c.frame i op (view s) x y)
    (b : Inputs d.req d.frame i op (view t) x' y') :
    ∃ u v es, Called c s u i op x y es ∧ Called d t v i op x' y' es ∧ es.length = fieldCost op := by
  have matchArgs := h.agree g same
  cases op with
  | add =>
    obtain ⟨es,len,p,q⟩ := Add.raw (l := c.base) (r := d.base)
      (fa := c.adx) (fb := d.adx) (addition h h.pc a)
      (addition g g.pc b)
      same.base same.adx matchArgs
    obtain ⟨l,le⟩ := Add.answer_correct (addition h h.pc a)
    obtain ⟨r,re⟩ := Add.answer_correct (addition g g.pc b)
    exact ⟨_,_,es,⟨p,l,h.leaf a le⟩,⟨q,r,g.leaf b re⟩,len⟩
  | sub | minus =>
    obtain ⟨es,len,p,q⟩ := Sub.raw (l := c.base) (r := d.base)
      (fa := c.adx) (fb := d.adx) (subtraction h h.pc a)
      (subtraction g g.pc b)
      same.base same.adx matchArgs
    obtain ⟨l,le⟩ := Sub.answer_correct (subtraction h h.pc a)
    obtain ⟨r,re⟩ := Sub.answer_correct (subtraction g g.pc b)
    exact ⟨_,_,es,⟨p,l,h.leaf a le⟩,⟨q,r,g.leaf b re⟩,len⟩
  | scale | weight | factor | finish =>
    obtain ⟨es,len,p,q⟩ := Multiply.raw (l := c.base) (r := d.base)
      (fa := c.adx) (fb := d.adx) (Multiply.call (h.multiply h.pc) h.blocks y (h.inputs a).2)
      (Multiply.call (g.multiply g.pc) g.blocks y' (g.inputs b).2)
      same.base same.adx matchArgs
    obtain ⟨l,le⟩ := h.product a rfl h.pc
    obtain ⟨r,re⟩ := g.product b rfl g.pc
    exact ⟨_,_,es,⟨p,l,le⟩,⟨q,r,re⟩,len⟩

end Crypto.Kzg.Evaluate.X86_64
