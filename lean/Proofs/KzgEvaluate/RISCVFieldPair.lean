import Proofs.KzgEvaluate.RISCVRaw

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

structure Public (c d : Context) : Prop where
  base : c.base = d.base
  stack : c.frame = d.frame
  req : c.req = d.req

variable {c d : Context} {s t : CPU} {i : Nat} {op : Field} {x y x' y' : Fr}

theorem AtField.agree (h : AtField c s i op) (g : AtField d t i op) (same : Public c d) :
    Agreement s t := by
  constructor
  · rw [h.stack,g.stack,same.stack]
  · rw [h.left,g.left,same.stack,same.req]
  · rw [h.right,g.right,same.stack,same.req]
  · rw [h.dest,g.dest,same.stack,same.req]
  · rw [h.ret,g.ret,same.base]

structure Called (c : Context) (s t : CPU) (i : Nat) (op : Field) (x y : Fr)
    (es : List (List Access)) : Prop where
  path : c.Path s es t
  returned : ChildReturn s t
  effect : Applied c.req c.frame i op (view s) (view t) x y

theorem AtField.leaf (h : AtField c s i op) (a : Inputs c.req c.frame i op (view s) x y)
    (res : LeafResult op.referenceBytes (view s) (view t)
      (s.reg 10#5) (s.reg 11#5) (s.reg 12#5)) :
    Applied c.req c.frame i op (view s) (view t) x y := by
  rw [h.left,h.right,h.dest] at res
  have eq : (Region.mk (op.dest c.req c.frame i).base 32) = op.dest c.req c.frame i := by
    cases op <;> rfl
  have stable := res.stable
  rw [eq] at stable
  exact a.apply (fun p _ => stable p) res.value

private theorem AtField.multiply_effect (h : AtField c s i op)
    (v : op.value x y = x*y) {m : Arm64.Memory}
    (stored : FieldCall c.frame (FrMul.RISCV64.resultRegion s) s.mem m (x*y)) :
    Applied c.req c.frame i op s.mem m x y := by
  have eq : FrMul.RISCV64.resultRegion s = op.dest c.req c.frame i := by
    change Region.mk (s.reg 12#5) 32 = _
    rw [h.dest]
    cases op <;> rfl
  unfold Applied
  rw [v,← eq]
  exact stored

attribute [local irreducible] Crypto.Poly1305.RISCV64.execute

theorem AtField.product (h : AtField c s i op) (a : Inputs c.req c.frame i op (view s) x y)
    (v : op.value x y = x*y)
    (pc : s.pc = c.mul) :
    let out := Crypto.Poly1305.RISCV64.execute FrMul.RISCV64.program s
    ChildReturn s out ∧ Applied c.req c.frame i op s.mem out.mem x y := by
  exact ⟨Multiply.returned (Multiply.call (h.multiply pc) h.blocks y (h.inputs a).2),
    h.multiply_effect v (Multiply.writes (h.multiply pc) h.blocks x y (h.inputs a).1 (h.inputs a).2)⟩

namespace Add
open Crypto.Kzg.FrAdd.RISCV64

theorem raw_at {l r : Address} (a : Invocation (receiver l .add)) (b : Invocation (receiver r .add))
    (ha : a.cpu = s) (hb : b.cpu = t)
    (base : l = r)
    (codeA : Loaded (images l) s.mem) (codeB : Loaded (images r) t.mem)
    (same : Agreement s t) :
    ∃ es : List (List Access), es.length = cost ∧
      Replay (images l) s es (Crypto.P256.ModAdd.RISCV64.execute code s) ∧
      Replay (images r) t es (Crypto.P256.ModAdd.RISCV64.execute code t) := by
  subst s t
  exact raw a b base codeA codeB same

theorem answer_at {base : Address} (z : Invocation base) (e : z.cpu = s) :
    ChildReturn s (Crypto.P256.ModAdd.RISCV64.execute code s) ∧
    LeafResult FrAdd.referenceBytes (view s) (view (Crypto.P256.ModAdd.RISCV64.execute code s))
      (s.reg 10#5) (s.reg 11#5) (s.reg 12#5) := by
  subst s
  exact answer_correct z

end Add

namespace Sub
open Crypto.Kzg.FrSub.RISCV64

theorem raw_at {l r : Address} (a : Invocation (receiver l .sub)) (b : Invocation (receiver r .sub))
    (ha : a.cpu = s) (hb : b.cpu = t)
    (base : l = r)
    (codeA : Loaded (images l) s.mem) (codeB : Loaded (images r) t.mem)
    (same : Agreement s t) :
    ∃ es : List (List Access), es.length = cost ∧
      Replay (images l) s es (Crypto.P256.ModAdd.RISCV64.execute code s) ∧
      Replay (images r) t es (Crypto.P256.ModAdd.RISCV64.execute code t) := by
  subst s t
  exact raw a b base codeA codeB same

theorem answer_at {base : Address} (z : Invocation base) (e : z.cpu = s) :
    ChildReturn s (Crypto.P256.ModAdd.RISCV64.execute code s) ∧
    LeafResult FrSub.referenceBytes (view s) (view (Crypto.P256.ModAdd.RISCV64.execute code s))
      (s.reg 10#5) (s.reg 11#5) (s.reg 12#5) := by
  subst s
  exact answer_correct z

end Sub

namespace Multiply
open Crypto.Kzg.FrMul.RISCV64

theorem raw_at {l r : Address} (a : Invocation (receiver l .scale)) (b : Invocation (receiver r .scale))
    (ha : a.cpu = s) (hb : b.cpu = t)
    (base : l = r)
    (codeA : Loaded (images l) s.mem) (codeB : Loaded (images r) t.mem)
    (same : Agreement s t) :
    ∃ es : List (List Access), es.length = cost ∧
      Replay (images l) s es (Crypto.Poly1305.RISCV64.execute program s) ∧
      Replay (images r) t es (Crypto.Poly1305.RISCV64.execute program t) := by
  subst s t
  exact raw a b base codeA codeB same

end Multiply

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
    obtain ⟨es,len,p,q⟩ := Add.raw_at (s := s) (t := t) (l := c.base) (r := d.base)
      (addition h h.pc a)
      (addition g g.pc b)
      rfl rfl same.base h.ready.code g.ready.code matchArgs
    obtain ⟨l,le⟩ := Add.answer_at (addition h h.pc a) rfl
    obtain ⟨r,re⟩ := Add.answer_at (addition g g.pc b) rfl
    exact ⟨_,_,es,⟨p,l,h.leaf a le⟩,⟨q,r,g.leaf b re⟩,len⟩
  | sub | minus =>
    obtain ⟨es,len,p,q⟩ := Sub.raw_at (s := s) (t := t) (l := c.base) (r := d.base)
      (subtraction h h.pc a)
      (subtraction g g.pc b)
      rfl rfl same.base h.ready.code g.ready.code matchArgs
    obtain ⟨l,le⟩ := Sub.answer_at (subtraction h h.pc a) rfl
    obtain ⟨r,re⟩ := Sub.answer_at (subtraction g g.pc b) rfl
    exact ⟨_,_,es,⟨p,l,h.leaf a le⟩,⟨q,r,g.leaf b re⟩,len⟩
  | scale | weight | factor | finish =>
    obtain ⟨es,len,p,q⟩ := Multiply.raw_at (s := s) (t := t) (l := c.base) (r := d.base)
      (Multiply.call (h.multiply h.pc) h.blocks y (h.inputs a).2)
      (Multiply.call (g.multiply g.pc) g.blocks y' (g.inputs b).2)
      rfl rfl same.base h.ready.code g.ready.code matchArgs
    obtain ⟨l,le⟩ := h.product a rfl h.pc
    obtain ⟨r,re⟩ := g.product b rfl g.pc
    exact ⟨_,_,es,⟨p,l,le⟩,⟨q,r,re⟩,len⟩

end Crypto.Kzg.Evaluate.RISCV64
