import Proofs.Secp256k1Verify.RISCVDecodeStart

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.RISCV64 (Access Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations observations_append dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Sign.RISCV64 (run_append)

structure Decoded (base : BitVec 64) (s : CPU) (events : List (List Crypto.RISCV64.Access)) (t : CPU) : Prop where
  start : DecodeStart base s
  run : Replay (LiftX.RISCV64.imagesAt (liftBase base)) (liftStart s) events t
  finish : ∃ u, LiftX.RISCV64.Result (liftBase base) (liftStart s) u ∧ LiftX.RISCV64.Returned (liftStart s) u t
  cost : events.length ≤ LiftX.RISCV64.stepBound

attribute [local irreducible] liftStart entrance initialKey
variable {base s t}

theorem DecodeStart.paired (h : DecodeStart base s) (g : DecodeStart base t)
    (stack : s.reg 2 = t.reg 2) (input : s.reg 10 = t.reg 10)
    (key : initialKey s = initialKey t) :
    ∃ u v tr, Decoded base s tr u ∧ Decoded base t tr v := by
  have same := h.public g stack input key
  obtain ⟨u,p,runA,obsA,f⟩ := h.child.body
  obtain ⟨v,q,runB,obsB,j⟩ := g.child.body
  obtain ⟨endA,retA⟩ := h.child.exit_path runA f
  obtain ⟨endB,retB⟩ := g.child.exit_path runB j
  have trace := LiftX.RISCV64.Observed.public_trace h.child g.child same obsA obsB
  have last := LiftX.RISCV64.leave_public h.child g.child same runA runB f j
  refine ⟨_,Crypto.Poly1305.RISCV64.execute LiftX.RISCV64.leave v,_,⟨h,runA.append endA,⟨u,f,retA⟩,?_⟩,?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add obsA.bound (Nat.le_of_eq (LiftX.RISCV64.blockTrace_length LiftX.RISCV64.leave u))
  · rw [trace,last]
    refine ⟨g,runB.append endB,⟨v,j,retB⟩,?_⟩
    rw [List.length_append]
    exact Nat.add_le_add obsB.bound (Nat.le_of_eq (LiftX.RISCV64.blockTrace_length LiftX.RISCV64.leave v))

end Crypto.Secp256k1.Verify.RISCV64
