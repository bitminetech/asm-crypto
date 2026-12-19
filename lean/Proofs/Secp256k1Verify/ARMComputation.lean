import Proofs.Secp256k1Verify.ARMBeforeScan
import Proofs.Secp256k1Verify.ARMPlace

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Sign.ARM64 (storeWords store_public store_effect reduction reduction_public reduction_effect)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)
open ECDH.ARM64 (Reads)
open Crypto.AES128CTR.ARM64 (PublicRegisters)

variable {base d} {s t : State} {q : PointMul.Point} {ev n}
attribute [local irreducible] runDecoded decodedEvents check

theorem Scan.constants (h : Scan base d q 3 316 s)
    (g : Scan base d q 3 316 t) (stack : s.sp = t.sp) :
    ∃ u v es, Walk base s es u 48 ∧ Walk base t es v 48 ∧
      Setup base d q 5 440 u ∧ Setup base d q 5 440 v := by
  have h0 : Setup base d q 0 316 s := ⟨h,by intro j hj;omega,by intro ht;omega⟩
  have g0 : Setup base d q 0 316 t := ⟨g,by intro j hj;omega,by intro ht;omega⟩
  obtain ⟨u1,v1,e1,p1,r1,h1,g1⟩ := h0.pair_one g0 stack
  obtain ⟨u2,v2,e2,p2,r2,h2,g2⟩ := h1.pair_square g1 (p1.stack.trans (stack.trans r1.stack.symm))
  obtain ⟨u3,v3,e3,p3,r3,h3,g3⟩ := h2.pair_x g2 (p2.stack.trans ((p1.stack.trans (stack.trans r1.stack.symm)).trans r2.stack.symm))
  obtain ⟨u4,v4,e4,p4,r4,h4,g4⟩ := h3.pair_y g3 (p3.stack.trans ((p2.stack.trans ((p1.stack.trans (stack.trans r1.stack.symm)).trans r2.stack.symm)).trans r3.stack.symm))
  obtain ⟨u5,v5,e5,p5,r5,h5,g5⟩ := h4.pair_z g4 (p4.stack.trans ((p3.stack.trans ((p2.stack.trans ((p1.stack.trans (stack.trans r1.stack.symm)).trans r2.stack.symm)).trans r3.stack.symm)).trans r4.stack.symm))
  exact ⟨_,_,_,((((p1.join p2).join p3).join p4).join p5).bound (by decide),((((r1.join r2).join r3).join r4).join r5).bound (by decide),h5,g5⟩

inductive Computation (base : BitVec 64) (s : State) (d : Request) (q : PointMul.Point) :
    List Crypto.ARM64.Imported.InstructionObservation → State → Prop where
  | rejected {u front} (early : Walk base s front u 401)
      (post : Verdict base s u (check q d.e d.r d.z)) :
      Computation base s d q front u
  | full {u front body v} (setup : Walk base s front u 449)
      (math : ArithmeticPath base u d.e d.r d.z q body v) :
      Computation base s d q (front ++ body) v

theorem Walk.reject {k} (p : Walk base s ev t n)
    (h : Scan base d q k 760 t)
    (no : ¬ ((0 < d.r ∧ d.r < order) ∧ 0 < d.z ∧ d.z ≤ order / 2)) :
    Verdict base s t (check q d.e d.r d.z) := by
  refine ⟨h.pc,?_,p.stack,p.output,p.platform,h.live,p.stable,h.context.point⟩
  rw [check,h.zero]
  split
  · rename_i yes
    rw [if_neg (fun eq => no ⟨yes,eq⟩)];rfl
  · rfl

theorem BeforeScan.compute (h : BeforeScan base d q s)
    (g : BeforeScan base d q t) (stack : s.sp = t.sp) :
    ∃ u v es, Computation base s d q es u ∧ Computation base t d q es v := by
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

theorem Computation.result (p : Computation base s d q ev t) :
    Verdict base s t (check q d.e d.r d.z) := by
  cases p with
  | rejected _ post => exact post
  | full setup math =>
    cases math with
    | done _ _ post =>
      have z := post.same
      rw [setup.stack] at z
      exact ⟨post.pc,post.flag,post.stack.trans setup.stack,post.output.trans setup.output,
        post.platform.trans setup.platform,post.live,setup.stable.trans z,post.context⟩

theorem Computation.cost (p : Computation base s d q ev t) : ev.length ≤ 21116649 := by
  cases p with
  | rejected early _ => exact early.cost.trans (by decide)
  | full setup math => rw [List.length_append];exact Nat.add_le_add setup.cost math.cost

end Crypto.Secp256k1.Verify.ARM64
