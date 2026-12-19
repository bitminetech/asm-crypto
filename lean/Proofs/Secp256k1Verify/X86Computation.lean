import Proofs.Secp256k1Verify.X86BeforeScan
import Proofs.Secp256k1Verify.X86Place

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes DataGrants trace_append data_grants_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Sign.X86_64 (storeWords store_public store_effect reduction reduction_public reduction_effect Allowed store_grants reduction_grants)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)

variable {base a b d} {s t : Cpu} {q : PointMul.Point} {ev n}
attribute [local irreducible] runOps parentTrace check

theorem Scan.constants (h : Scan base a d q 3 390 s)
    (g : Scan base b d q 3 390 t) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ u v es, Walk base a s es u 48 ∧ Walk base b t es v 48 ∧
      Setup base a d q 5 631 u ∧ Setup base b d q 5 631 v := by
  have h0 : Setup base a d q 0 390 s := ⟨h,by intro j hj;omega,by intro ht;omega⟩
  have g0 : Setup base b d q 0 390 t := ⟨g,by intro j hj;omega,by intro ht;omega⟩
  obtain ⟨u1,v1,e1,p1,r1,h1,g1⟩ := h0.pair_one g0 stack
  obtain ⟨u2,v2,e2,p2,r2,h2,g2⟩ := h1.pair_square g1 (p1.stack.trans (stack.trans r1.stack.symm))
  obtain ⟨u3,v3,e3,p3,r3,h3,g3⟩ := h2.pair_x g2 (p2.stack.trans ((p1.stack.trans (stack.trans r1.stack.symm)).trans r2.stack.symm))
  obtain ⟨u4,v4,e4,p4,r4,h4,g4⟩ := h3.pair_y g3 (p3.stack.trans ((p2.stack.trans ((p1.stack.trans (stack.trans r1.stack.symm)).trans r2.stack.symm)).trans r3.stack.symm))
  obtain ⟨u5,v5,e5,p5,r5,h5,g5⟩ := h4.pair_z g4 (p4.stack.trans ((p3.stack.trans ((p2.stack.trans ((p1.stack.trans (stack.trans r1.stack.symm)).trans r2.stack.symm)).trans r3.stack.symm)).trans r4.stack.symm))
  exact ⟨_,_,_,((((p1.join p2).join p3).join p4).join p5).bound (by decide),((((r1.join r2).join r3).join r4).join r5).bound (by decide),h5,g5⟩

inductive Computation (base : BitVec 64) (a : Authority) (s : Cpu) (d : Request) (q : PointMul.Point) :
    List Crypto.X86_64.Event → Cpu → Prop where
  | rejected {u front} (early : Walk base a s front u 401)
      (post : Verdict base a s u (check q d.e d.r d.z)) :
      Computation base a s d q front u
  | full {u front body v} (setup : Walk base a s front u 449)
      (math : ArithmeticPath base a u d.e d.r d.z q body v) :
      Computation base a s d q (front ++ body) v

theorem Walk.reject {k} (p : Walk base a s ev t n)
    (h : Scan base a d q k 1107 t)
    (no : ¬ ((0 < d.r ∧ d.r < order) ∧ 0 < d.z ∧ d.z ≤ order / 2)) :
    Verdict base a s t (check q d.e d.r d.z) := by
  refine ⟨h.pc,?_,p.stack,p.output,h.live,p.stable,h.context.point⟩
  rw [check,h.zero]
  split
  · rename_i yes
    rw [if_neg (fun eq => no ⟨yes,eq⟩)];rfl
  · rfl

theorem BeforeScan.compute (h : BeforeScan base a d q s)
    (g : BeforeScan base b d q t) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ u v es, Computation base a s d q es u ∧ Computation base b t d q es v := by
  obtain ⟨i,j,_,p,l,f,k⟩ := h.paired g stack
  unfold Routed at f k
  split at f
  · rename_i yes
    rw [if_pos yes] at k
    obtain ⟨u,v,_,b₁,b₂,c₁,c₂⟩ := f.constants k (p.stack.trans (stack.trans l.stack.symm))
    have w := p.join b₁
    have z := l.join b₂
    obtain ⟨_,_,_,m₁,m₂⟩ := (c₁.accept yes).paired (c₂.accept yes)
      (w.stack.trans (stack.trans z.stack.symm)) (c₁.pool.trans c₂.pool.symm)
    exact ⟨_,_,_,.full w m₁,.full z m₂⟩
  · rename_i no
    rw [if_neg no] at k
    obtain ⟨_,x₁⟩ := f
    obtain ⟨_,x₂⟩ := k
    exact ⟨_,_,_,.rejected p (p.reject x₁ no),.rejected l (l.reject x₂ no)⟩

theorem Computation.result (p : Computation base a s d q ev t) :
    Verdict base a s t (check q d.e d.r d.z) := by
  cases p with
  | rejected _ post => exact post
  | full setup math =>
    cases math with
    | done _ _ post =>
      have z := post.same
      rw [setup.stack] at z
      exact ⟨post.pc,post.flag,post.stack.trans setup.stack,post.output.trans setup.output,
        post.live,setup.stable.trans z,post.context⟩

theorem Computation.cost (p : Computation base a s d q ev t) : ev.length ≤ 21116649 := by
  cases p with
  | rejected early _ => exact early.cost.trans (by decide)
  | full setup math => rw [List.length_append];exact Nat.add_le_add setup.cost math.cost

end Crypto.Secp256k1.Verify.X86_64
