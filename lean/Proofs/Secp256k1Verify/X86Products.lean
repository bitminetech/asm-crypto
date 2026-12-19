import Proofs.Secp256k1Verify.X86PointSetup

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

attribute [local irreducible] pointEntry pointSetup pointEvents PointMul.reference PointAdd.reference doubleProduct

structure Products (base : BitVec 64) (a : Authority) (s : Cpu) (j k : Nat) (q : PointMul.Point) : Prop where
  context : PointContext base a (s.regs.get .rsp) s
  pc : s.rip = base + BitVec.ofNat 64 (pointOffset .generator)
  live : s.ms = none
  gen : Coordinates (byteView s.mem) (s.regs.get .rsp + 96#64) generator
  peer : Coordinates (byteView s.mem) (s.regs.get .rsp + 0#64) q
  first : (readLimbs (byteView s.mem) (s.regs.get .rsp + 672#64)).value = j
  second : (readLimbs (byteView s.mem) (s.regs.get .rsp + 704#64)).value = k

inductive PointPath (base : BitVec 64) (a : Authority) (s : Cpu) (j k : Nat) (q : PointMul.Point) :
    List Crypto.X86_64.Event → Cpu → Prop where
  | run {u v w t f g h l}
      (one : Multiply.Path base a s j generator f u)
      (two : Peer.Path base a u k q g v)
      (add : Combine.Path base a v (PointMul.reference j generator) (PointMul.reference k q) h w)
      (finish : Affine.Path base a w (PointAdd.reference (PointMul.reference j generator) (PointMul.reference k q)) l t) :
      PointPath base a s j k q
        ((pointEvents .generator s ++ f) ++ (pointEvents .peer u ++ g) ++
         (pointEvents .combine v ++ h) ++ (pointEvents .normalize w ++ l)) t

variable {base a b s t u v w j k q f g h l events}

theorem Products.start (p : Products base a s j k q) : Multiply.Ready base a s j generator :=
  p.context.generatorReady p.live p.pc p.gen p.first

theorem Products.next (p : Products base a s j k q) (one : Multiply.Path base a s j generator f u) :
    Peer.Ready base a u k q := by
  apply (p.context.afterMultiply one).peerReady one.back.live one.back.pc
  · rw [one.back.stack]
    exact one.update.point 0 (by decide) (by decide) p.peer
  · rw [one.back.stack]
    exact (congrArg Crypto.P256.ModAdd.Words.value (one.update.word 704 (by decide) (by decide))).trans p.second

theorem Products.combine (p : Products base a s j k q)
    (one : Multiply.Path base a s j generator f u) (two : Peer.Path base a u k q g v) :
    Combine.Ready base a v (PointMul.reference j generator) (PointMul.reference k q) := by
  apply ((p.context.afterMultiply one).afterPeer two).combineReady two.back.live two.back.pc
  · rw [two.back.stack]
    apply two.update.point 192 (by decide) (by decide)
    rw [one.back.stack]
    exact one.value
  · rw [two.back.stack]
    exact two.value

theorem Products.finish (p : Products base a s j k q)
    (one : Multiply.Path base a s j generator f u) (two : Peer.Path base a u k q g v) (add : Combine.Path base a v (PointMul.reference j generator) (PointMul.reference k q) h w) :
    Affine.Ready base a w (PointAdd.reference (PointMul.reference j generator) (PointMul.reference k q)) := by
  apply (((p.context.afterMultiply one).afterPeer two).afterCombine add).normalizeReady add.back.live add.back.pc
  rw [add.back.stack]
  exact add.value

theorem Products.paired {j₂ k₂ q₂} (p : Products base a s j k q) (d : Products base b t j₂ k₂ q₂)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ u v events, PointPath base a s j k q events u ∧ PointPath base b t j₂ k₂ q₂ events v := by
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

structure PointEnd (base : BitVec 64) (a : Authority) (s t : Cpu) (z : Nat) : Prop where
  context : PointContext base a (t.regs.get .rsp) t
  value : (readLimbs (byteView t.mem) (t.regs.get .rsp + 480#64)).value = z
  pc : t.rip = base + 987#64
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp
  pool : t.regs.get .r15 = s.regs.get .r15
  output : t.regs.get .rbx = s.regs.get .rbx
  flag : t.regs.get .rbp = s.regs.get .rbp
  direction : t.flags.df = s.flags.df
  update : BufferUpdate (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920 192 352

theorem Products.endState (p : Products base a s j k q) (path : PointPath base a s j k q events t) :
    PointEnd base a s t (doubleProduct j k q) := by
  cases path with
  | run a₁ a₂ a₃ a₄ =>
    refine ⟨((((p.context.afterMultiply a₁).afterPeer a₂).afterCombine a₃).afterAffine a₄),
      ?_,a₄.back.pc,a₄.back.live,
      a₄.back.stack.trans (a₃.back.stack.trans (a₂.back.stack.trans a₁.back.stack)),
      a₄.back.pool.trans (a₃.back.pool.trans (a₂.back.pool.trans a₁.back.pool)),
      a₄.back.output.trans (a₃.back.output.trans (a₂.back.output.trans a₁.back.output)),
      a₄.back.valid.trans (a₃.back.valid.trans (a₂.back.valid.trans a₁.back.valid)),
      a₄.back.direction.trans (a₃.back.direction.trans (a₂.back.direction.trans a₁.back.direction)),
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

end Crypto.Secp256k1.Verify.X86_64
