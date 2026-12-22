import Proofs.Secp256k1Verify.X86Budget
import Proofs.Secp256k1Verify.Check

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Sign (order bit64)
open ECDH.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 renaming execute → runOps

attribute [local irreducible] runOps parentTrace quotient doubleProduct inverse

structure Verdict (base : BitVec 64) (a : Authority) (s t : Cpu) (b : Bool) : Prop where
  pc : t.rip = base + 1107#64
  flag : t.regs.get .rbp = bit64 b
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbx = s.regs.get .rbx
  live : t.ms = none
  same : Stable (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920
  context : PointContext base a (t.regs.get .rsp) t

structure Accepted (base : BitVec 64) (a : Authority) (s : Cpu) (e r z : Nat) (q : PointMul.Point) : Prop where
  prepared : Prepared base a s r z (e % order) q
  rValid : 0 < r ∧ r < order
  sValid : 0 < z ∧ z ≤ order / 2
  zero : s.regs.get .rbp = 0#64

inductive ArithmeticPath (base : BitVec 64) (a : Authority) (s : Cpu) (e r z : Nat) (q : PointMul.Point) :
    List Crypto.X86_64.Event → Cpu → Prop where
  | done {u events} (body : Calculation base a s r z (e % order) q events u)
      (start : CompareStart base a u)
      (post : Verdict base a s (runOps checkX u) (check q e r z)) :
      ArithmeticPath base a s e r z q (events ++ parentTrace checkX u) (runOps checkX u)

variable {base a b s t e r z q events}

theorem Calculation.compared (p : Calculation base a s r z e q events t) :
    ComparedInput base a s t r (doubleProduct (quotient e (inverse z)) (quotient r (inverse z)) q) := by
  cases p with
  | run _ _ result => exact result

theorem Accepted.start (h : Accepted base a s e r z q)
    (p : Calculation base a s r z (e % order) q events t) : CompareStart base a t :=
  p.compared.start h.prepared.cursor.context h.zero

theorem Accepted.verdict (h : Accepted base a s e r z q)
    (p : Calculation base a s r z (e % order) q events t) :
    Verdict base a s (runOps checkX t) (check q e r z) := by
  have v := p.compared
  have c := (h.start p).checked
  refine ⟨?_,?_,c.stack.trans v.stack,c.output.trans v.output,c.live,?_,?_⟩
  · rw [c.pc,v.pc,BitVec.add_assoc];rfl
  · rw [c.flag,v.value,v.residue,check,if_pos h.rValid,if_pos h.sValid]
  · rw [c.memory]
    exact v.stable
  · rw [c.stack]
    apply v.context.transfer
    · rw [c.memory]; exact Stable.refl _ _ _

theorem Accepted.paired {e₂ r₂ z₂ q₂} (h : Accepted base a s e r z q)
    (g : Accepted base b t e₂ r₂ z₂ q₂)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (pool : s.regs.get .r15 = t.regs.get .r15) :
    ∃ u v trace, ArithmeticPath base a s e r z q trace u ∧ ArithmeticPath base b t e₂ r₂ z₂ q₂ trace v := by
  obtain ⟨l,k,ev,p,d⟩ := h.prepared.paired g.prepared stack pool
  have one := h.start p
  have two := g.start d
  have eq := one.paired two (p.compared.stack.trans (stack.trans d.compared.stack.symm))
    (p.compared.pool.trans (pool.trans d.compared.pool.symm))
  refine ⟨runOps checkX l,runOps checkX k,_,.done p one (h.verdict p),?_⟩
  rw [eq]
  exact .done d two (g.verdict d)

theorem ArithmeticPath.cost (p : ArithmeticPath base a s e r z q events t) : events.length ≤ 21116200 := by
  cases p with
  | done body _ _ =>
    rw [List.length_append,ECDH.X86_64.parent_trace_length]
    exact Nat.add_le_add body.cost (by decide +kernel : checkX.length ≤ 72)

end Crypto.Secp256k1.Verify.X86_64
