import Proofs.KzgBatchInverse.X86Cuts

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



open Crypto.Poly1305.X86_64 (move move_effect)

variable {c d : Context} {s t : Cpu} {i : Nat}

theorem Cursor.findFront_public (h : Cursor c i 76 s) (g : Cursor d i 76 t) (same : Public c d) :
    parentTrace addresses s = parentTrace addresses t ∧ (parentTrace addresses s).length ≤ 4 := by
  have pc : s.rip = t.rip := by rw [h.pc,g.pc,same.base]
  simp only [addresses,parentTrace]
  rw [Crypto.Poly1305.X86_64.move_effect _ _ _ h.live,Crypto.Poly1305.X86_64.move_effect _ _ _ g.live,
    step_shift_reg_nonzero .shl .q .r14 _ (by exact h.live) (by decide),
    step_shift_reg_nonzero .shl .q .r14 _ (by exact g.live) (by decide),
    step_lea _ _ _ (by exact h.live) rfl,step_lea _ _ _ (by exact g.live) rfl]
  simp only [pc]
  exact ⟨rfl,Nat.le_refl _⟩

theorem Cursor.findFront (h : Cursor c i 76 s) :
    Passed c i 90 s (execute addresses s) (parentTrace addresses s) ∧
    Addressed c i (execute addresses s) := by
  have eff := address_effect s h.live
  have path : c.Path s (parentTrace addresses s) (execute addresses s) :=
    .main (fragment_replay (addressStart_checked c.adx) h.pc h.ready.code h.ready.rights
      (by exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩) eff.live)
  have mem := congrArg byteView eff.memory
  refine ⟨⟨path,⟨?_,h.active.same path mem,?_⟩,mem⟩,⟨?_,?_⟩⟩
  · exact ⟨eff.live,eff.stack.trans h.stack,eff.dest.trans h.dest,eff.source.trans h.source,
      eff.count.trans h.count,eff.index.trans h.index⟩
  · rw [eff.pc,h.pc,BitVec.add_assoc];rfl
  · rw [eff.input,h.index,h.source,scaled,BitVec.add_comm];rfl
  · rw [eff.output,h.index,h.dest,scaled];rfl

theorem Cursor.decrease_public (h : Cursor c (i+1) 229 s) (g : Cursor d (i+1) 229 t) (same : Public c d) :
    parentTrace retreat s = parentTrace retreat t ∧ (parentTrace retreat s).length ≤ 4 := by
  have pc : s.rip = t.rip := by rw [h.pc,g.pc,same.base]
  simp only [retreat,parentTrace,pc]
  exact ⟨rfl,by change 1 ≤ 4;decide⟩

theorem Cursor.decrease (h : Cursor c (i+1) 229 s) :
    Passed c i 233 s (execute retreat s) (parentTrace retreat s) := by
  have eff := retreat_effect s h.live
  have path : c.Path s (parentTrace retreat s) (execute retreat s) :=
    .main (fragment_replay (retreat_checked c.adx) h.pc h.ready.code h.ready.rights
      (by exact ⟨⟨[],rfl,by simp⟩,trivial⟩) eff.2.2.2)
  have mem := congrArg byteView eff.2.2.1
  refine ⟨path,⟨?_,h.active.same path mem,?_⟩,mem⟩
  · refine ⟨eff.2.2.2,?_,?_,?_,?_,?_⟩
    all_goals simp (config := {decide := true}) [eff.1,h.stack,h.source,h.dest,h.count,h.index,BitVec.ofNat_add,BitVec.add_sub_cancel]
  · rw [eff.2.1,h.pc,BitVec.add_assoc];rfl

theorem Cursor.findBack_public (h : Cursor c i 233 s) (g : Cursor d i 233 t) (same : Public c d) :
    parentTrace addresses s = parentTrace addresses t ∧ (parentTrace addresses s).length ≤ 4 := by
  have pc : s.rip = t.rip := by rw [h.pc,g.pc,same.base]
  simp only [addresses,parentTrace]
  rw [Crypto.Poly1305.X86_64.move_effect _ _ _ h.live,Crypto.Poly1305.X86_64.move_effect _ _ _ g.live,
    step_shift_reg_nonzero .shl .q .r14 _ (by exact h.live) (by decide),
    step_shift_reg_nonzero .shl .q .r14 _ (by exact g.live) (by decide),
    step_lea _ _ _ (by exact h.live) rfl,step_lea _ _ _ (by exact g.live) rfl]
  simp only [pc]
  exact ⟨rfl,Nat.le_refl _⟩

theorem Cursor.findBack (h : Cursor c i 233 s) :
    Passed c i 247 s (execute addresses s) (parentTrace addresses s) ∧
    Addressed c i (execute addresses s) := by
  have eff := address_effect s h.live
  have path : c.Path s (parentTrace addresses s) (execute addresses s) :=
    .main (fragment_replay (addressEnd_checked c.adx) h.pc h.ready.code h.ready.rights
      (by exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩) eff.live)
  have mem := congrArg byteView eff.memory
  refine ⟨⟨path,⟨?_,h.active.same path mem,?_⟩,mem⟩,⟨?_,?_⟩⟩
  · exact ⟨eff.live,eff.stack.trans h.stack,eff.dest.trans h.dest,eff.source.trans h.source,
      eff.count.trans h.count,eff.index.trans h.index⟩
  · rw [eff.pc,h.pc,BitVec.add_assoc];rfl
  · rw [eff.input,h.index,h.source,scaled,BitVec.add_comm];rfl
  · rw [eff.output,h.index,h.dest,scaled];rfl

end Crypto.Kzg.BatchInverse.X86_64
