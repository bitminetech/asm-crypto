import Proofs.KzgBatchInverse.X86CopyTrace
import Proofs.KzgBatchInverse.X86Joint

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace callAt)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)




def blockSize (k : Transfer) : Nat := match k with | .output => 34 | _ => 39

structure SavedBlock (c : Context) (i off : Nat) (k : Transfer) (s t : Cpu) (es : List Event) : Prop where
  path : c.Path s es t
  cursor : Cursor c i (off + blockSize k) t
  store : Stored (k.dst c.frame (slot c.req.dest i)) (view s) (view t) (residue (view s) (k.src c.frame).base)
  input : t.regs.get .r14 = s.regs.get .r14
  output : t.regs.get .r15 = s.regs.get .r15

variable {c d : Context} {s t : Cpu} {i off : Nat} {k : Transfer}

theorem Cursor.destination (h : Cursor c i off s)
    (dst : k = .output → s.regs.get .r15 = (slot c.req.dest i).base) :
    k.dest (s.regs.get .rsp) (s.regs.get .r15) = (k.dst c.frame (slot c.req.dest i)).base := by
  rw [h.stack]
  cases k with
  | output => exact dst rfl
  | _ => rfl

theorem Cursor.save (h : Cursor c i off s) (hi : i < c.req.count)
    (dst : k = .output → s.regs.get .r15 = (slot c.req.dest i).base)
    (checked : checkFragment c.adx off (copyBlock k) = true) :
    SavedBlock c i off k s (execute (copyBlock k) s) (parentTrace (copyBlock k) s) := by
  have rights := h.layout.transport hi k
  have src : k.source c.frame.low = (k.src c.frame).base := rfl
  have eff := copy_effects k s h.live
  have grants : DataGrants c.auth (copyBlock k) s := by
    apply block_grants k s c.auth h.live
    · rw [h.stack,src]
      exact h.ready.readable (b := k.src c.frame) rights.read
    · rw [h.destination dst]
      exact h.ready.writable (b := k.dst c.frame (slot c.req.dest i)) rights.write rights.inside
  have path : c.Path s (parentTrace (copyBlock k) s) (execute (copyBlock k) s) :=
    .main (fragment_replay checked h.pc h.ready.code h.ready.rights grants eff.live)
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
  refine ⟨path,⟨⟨eff.live,(eff.stable .rsp (by decide)).trans h.stack,(eff.stable .rbx (by decide)).trans h.dest,(eff.stable .rbp (by decide)).trans h.source,(eff.stable .r12 (by decide)).trans h.count,(eff.stable .r13 (by decide)).trans h.index⟩,active,?_⟩,store,
    eff.stable .r14 (by decide),eff.stable .r15 (by decide)⟩
  rw [eff.pc,h.pc,BitVec.ofNat_add,BitVec.add_assoc]
  cases k <;> rfl

theorem Cursor.save_public (h : Cursor c i off s) (g : Cursor d i off t)
    (same : Public c d) (hi : i < c.req.count)
    (dst : k = .output → s.regs.get .r15 = (slot c.req.dest i).base)
    (other : k = .output → t.regs.get .r15 = (slot d.req.dest i).base) :
    parentTrace (copyBlock k) s = parentTrace (copyBlock k) t ∧ (parentTrace (copyBlock k) s).length ≤ 8 := by
  have pc : s.rip = t.rip := by rw [h.pc,g.pc,same.base]
  have sp : (s.regs.get .rsp) = (t.regs.get .rsp) := by rw [h.stack,g.stack,same.stack]
  have outEq : k = .output → s.regs.get .r15 = t.regs.get .r15 := by
    intro e
    rw [dst e,other e,same.req]
  exact ⟨SameCopy.block ⟨h.live,g.live,pc,sp,outEq⟩,(block_length _ _).le⟩

end Crypto.Kzg.BatchInverse.X86_64
