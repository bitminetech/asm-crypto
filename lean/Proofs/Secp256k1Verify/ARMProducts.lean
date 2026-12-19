import Proofs.Secp256k1Verify.ARMPointSetup

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

attribute [local irreducible] pointEntry pointSetup pointEvents PointMul.reference PointAdd.reference doubleProduct

structure Products (base : BitVec 64) (s : State) (j k : Nat) (q : PointMul.Point) : Prop where
  context : PointContext base (s.sp) s
  pc : s.pc = base + BitVec.ofNat 64 (pointOffset .generator)
  live : s.status = .Running
  gen : Coordinates s.mem (s.sp + 96#64) generator
  peer : Coordinates s.mem (s.sp + 0#64) q
  first : (readLimbs s.mem (s.sp + 672#64)).value = j
  second : (readLimbs s.mem (s.sp + 704#64)).value = k

inductive PointPath (base : BitVec 64) (s : State) (j k : Nat) (q : PointMul.Point) :
    List Crypto.ARM64.Imported.InstructionObservation → State → Prop where
  | run {u v w t f g h l}
      (one : Multiply.Path base s j generator f u)
      (two : Peer.Path base u k q g v)
      (add : Combine.Path base v (PointMul.reference j generator) (PointMul.reference k q) h w)
      (finish : Affine.Path base w (PointAdd.reference (PointMul.reference j generator) (PointMul.reference k q)) l t) :
      PointPath base s j k q
        ((pointEvents .generator s ++ f) ++ (pointEvents .peer u ++ g) ++
         (pointEvents .combine v ++ h) ++ (pointEvents .normalize w ++ l)) t

variable {base s t u v w j k q f g h l events}

theorem Products.start (p : Products base s j k q) : Multiply.Ready base s j generator :=
  p.context.generatorReady p.live p.pc p.gen p.first

theorem Products.next (p : Products base s j k q) (one : Multiply.Path base s j generator f u) :
    Peer.Ready base u k q := by
  apply (p.context.afterMultiply one).peerReady one.back.live one.back.pc
  · rw [one.back.stack]
    exact one.update.point 0 (by decide) (by decide) p.peer
  · rw [one.back.stack]
    exact (congrArg Crypto.P256.ModAdd.Words.value (one.update.word 704 (by decide) (by decide))).trans p.second

theorem Products.combine (p : Products base s j k q)
    (one : Multiply.Path base s j generator f u) (two : Peer.Path base u k q g v) :
    Combine.Ready base v (PointMul.reference j generator) (PointMul.reference k q) := by
  apply ((p.context.afterMultiply one).afterPeer two).combineReady two.back.live two.back.pc
  · rw [two.back.stack]
    apply two.update.point 192 (by decide) (by decide)
    rw [one.back.stack]
    exact one.value
  · rw [two.back.stack]
    exact two.value

theorem Products.finish (p : Products base s j k q)
    (one : Multiply.Path base s j generator f u) (two : Peer.Path base u k q g v) (add : Combine.Path base v (PointMul.reference j generator) (PointMul.reference k q) h w) :
    Affine.Ready base w (PointAdd.reference (PointMul.reference j generator) (PointMul.reference k q)) := by
  apply (((p.context.afterMultiply one).afterPeer two).afterCombine add).normalizeReady add.back.live add.back.pc
  rw [add.back.stack]
  exact add.value

theorem Products.paired {j₂ k₂ q₂} (p : Products base s j k q) (d : Products base t j₂ k₂ q₂)
    (stack : s.sp = t.sp) :
    ∃ u v events, PointPath base s j k q events u ∧ PointPath base t j₂ k₂ q₂ events v := by
  obtain ⟨_,_,_,a₁,b₁,e₁⟩ := Multiply.paired p.start d.start stack
  have st₁ := a₁.back.stack.trans (stack.trans b₁.back.stack.symm)
  obtain ⟨_,_,_,a₂,b₂,e₂⟩ := Peer.paired (p.next a₁) (d.next b₁) st₁
  have st₂ := a₂.back.stack.trans (st₁.trans b₂.back.stack.symm)
  obtain ⟨_,_,_,a₃,b₃,e₃⟩ := Combine.paired (p.combine a₁ a₂) (d.combine b₁ b₂) st₂
  have st₃ := a₃.back.stack.trans (st₂.trans b₃.back.stack.symm)
  obtain ⟨finalL,finalR,_,a₄,b₄,e₄⟩ := Affine.paired (p.finish a₁ a₂ a₃) (d.finish b₁ b₂ b₃) st₃
  refine ⟨finalL,finalR,_,.run a₁ a₂ a₃ a₄,?_⟩
  rw [e₁,e₂,e₃,e₄]
  exact .run b₁ b₂ b₃ b₄

structure PointEnd (base : BitVec 64) (s t : State) (z : Nat) : Prop where
  context : PointContext base (t.sp) t
  value : (readLimbs t.mem (t.sp + 480#64)).value = z
  pc : t.pc = base + 660#64
  live : t.status = .Running
  stack : t.sp = s.sp
  pool : t.readReg64 .x26 = s.readReg64 .x26
  output : t.readReg64 .x22 = s.readReg64 .x22
  flag : t.readReg64 .x23 = s.readReg64 .x23
  platform : t.readReg64 .x18 = s.readReg64 .x18
  update : BufferUpdate s.mem t.mem (s.sp) 928 192 352

theorem Products.endState (p : Products base s j k q) (path : PointPath base s j k q events t) :
    PointEnd base s t (doubleProduct j k q) := by
  cases path with
  | run a₁ a₂ a₃ a₄ =>
    refine ⟨((((p.context.afterMultiply a₁).afterPeer a₂).afterCombine a₃).afterAffine a₄),
      ?_,a₄.back.pc,a₄.back.live,
      a₄.back.stack.trans (a₃.back.stack.trans (a₂.back.stack.trans a₁.back.stack)),
      a₄.back.pool.trans (a₃.back.pool.trans (a₂.back.pool.trans a₁.back.pool)),
      a₄.back.valid.trans (a₃.back.valid.trans (a₂.back.valid.trans a₁.back.valid)),
      a₄.back.winner.trans (a₃.back.winner.trans (a₂.back.winner.trans a₁.back.winner)),
      a₄.back.platform.trans (a₃.back.platform.trans (a₂.back.platform.trans a₁.back.platform)),
      ?_⟩
    · unfold doubleProduct coord
      rw [a₄.back.stack]
      exact a₄.value
    · have u := a₂.update
      have v := a₃.update
      have w := a₄.update
      rw [a₃.back.stack,a₂.back.stack,a₁.back.stack] at w
      rw [a₂.back.stack,a₁.back.stack] at v
      rw [a₁.back.stack] at u
      refine ⟨a₁.update.space,by decide,?_⟩
      intro addr away gap
      exact (w.keep addr away (by omega)).trans ((v.keep addr away (by omega)).trans
        ((u.keep addr away (by omega)).trans (a₁.update.keep addr away (by omega))))

end Crypto.Secp256k1.Verify.ARM64
