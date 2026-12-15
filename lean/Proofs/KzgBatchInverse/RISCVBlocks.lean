import Proofs.KzgBatchInverse.RISCVCopyTrace
import Proofs.KzgBatchInverse.RISCVJoint

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)




def blockSize (k : Transfer) : Nat := match k with | .output => 24 | _ => 16

structure SavedBlock (c : Context) (i off : Nat) (k : Transfer) (s t : CPU) (es : List (List Access)) : Prop where
  path : c.Path s es t
  cursor : Cursor c i (off + blockSize k) t
  store : Stored (k.dst c.frame (slot c.req.dest i)) (view s) (view t) (residue (view s) (k.src c.frame).base)
  input : t.reg 21#5 = s.reg 21#5
  output : t.reg 22#5 = s.reg 22#5

variable {c d : Context} {s t : CPU} {i off : Nat} {k : Transfer}

theorem Cursor.destination (h : Cursor c i off s)
    (dst : k = .output → s.reg 22#5 = (slot c.req.dest i).base) :
    k.dest (s.reg 2#5) (s.reg 22#5) = (k.dst c.frame (slot c.req.dest i)).base := by
  rw [h.stack]
  cases k with
  | output => exact dst rfl
  | _ => rfl

theorem Cursor.save (h : Cursor c i off s) (hi : i < c.req.count)
    (dst : k = .output → s.reg 22#5 = (slot c.req.dest i).base)
    (checked : checkFragment (imagesAt c.entry) .main off (copyBlock k) = true) :
    SavedBlock c i off k s (execute (copyBlock k) s) (observations (copyBlock k) s) := by
  have rights := h.layout.transport hi k
  have src : k.source c.frame.low = (k.src c.frame).base := rfl
  have eff := copy_effects k s
  have grants : Crypto.X25519.Invert.RISCV64.DataGrants (copyBlock k) s := by
    apply block_grants k s
    · rw [h.stack,src]
      exact h.ready.readable (b := k.src c.frame) rights.read
    · rw [h.destination dst]
      exact h.ready.writable (b := k.dst c.frame (slot c.req.dest i)) rights.write rights.inside
  have path : c.Path s (observations (copyBlock k) s) (execute (copyBlock k) s) :=
    embed_main (fragment_replay checked h.pc h.ready.main h.ready.exec grants)
  have store : Stored (k.dst c.frame (slot c.req.dest i)) (view s) (view (execute (copyBlock k) s))
      (residue (view s) (k.src c.frame).base) := by
    unfold view
    rw [eff.memory,h.destination dst,h.stack,src]
    exact stored_transfer (view s) (k.src c.frame) (k.dst c.frame (slot c.req.dest i)) rights.read.valid rights.write.valid rfl rfl rights.apart
  have active : Active c (execute (copyBlock k) s) := by
    have b := h.layout.good.blocks
    cases k with
    | output => exact h.active.output path (store.frame.widen (h.layout.valid.writes hi))
    | product => exact h.active.stack path store.frame b.2.2.2.1 b.2.2.2.2.2.1
    | inverse => exact h.active.stack path store.frame b.2.2.2.2.1 b.2.2.2.2.2.2
  refine ⟨path,⟨⟨(eff.stable 2#5 (by decide)).trans h.stack,(eff.stable 9#5 (by decide)).trans h.dest,(eff.stable 18#5 (by decide)).trans h.source,(eff.stable 19#5 (by decide)).trans h.count,(eff.stable 20#5 (by decide)).trans h.index⟩,active,?_⟩,store,
    eff.stable 21#5 (by decide),eff.stable 22#5 (by decide)⟩
  rw [eff.pc,h.pc,BitVec.ofNat_add,BitVec.add_assoc]
  cases k <;> rfl

theorem Cursor.save_public (h : Cursor c i off s) (g : Cursor d i off t)
    (same : Public c d) (hi : i < c.req.count)
    (dst : k = .output → s.reg 22#5 = (slot c.req.dest i).base)
    (other : k = .output → t.reg 22#5 = (slot d.req.dest i).base) :
    observations (copyBlock k) s = observations (copyBlock k) t ∧ (observations (copyBlock k) s).length ≤ 8 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  have sp : (s.reg 2#5) = (t.reg 2#5) := by rw [h.stack,g.stack,same.stack]
  have outEq : k = .output → s.reg 22#5 = t.reg 22#5 := by
    intro e
    rw [dst e,other e,same.req]
  exact ⟨block_public _ _ _ pc sp outEq,(block_length _ _).le⟩

end Crypto.Kzg.BatchInverse.RISCV64
