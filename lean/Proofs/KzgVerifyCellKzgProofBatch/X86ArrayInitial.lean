import Proofs.KzgVerifyCellKzgProofBatch.X86ArrayMemory

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Arrays

open Blocks (Context Installed Retained)
open Crypto.Kzg.VerifyBlobKzgProofBatch.StackSlots (Preserved)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

variable {c : Context} {l : Layout} {v : Input} {u s : Cpu}

attribute [local irreducible] cpu

theorem Start.frame (h : Start c l v u s) :
    Preserved (stack u).body 112 (byteView s.mem) (byteView (cpu s).mem) := by
  rw [h.stores,h.passed.kept.stack]
  exact Columns.outside _ _ _ _ _

private theorem stableCount (h : Start c l v u s) :
    (cpu s).mem.readSize .q ((stack u).body + 112#64) =
      s.mem.readSize .q ((stack u).body + 112#64) := by
  rw [byteView_read64,byteView_read64]
  apply read64_eq_of_cells
  intro i
  apply h.frame
  rw [BitVec.add_assoc,BitVec.add_comm (stack u).body,BitVec.add_sub_cancel]
  exact (by decide +kernel : ∀ i : Fin 8, 112 ≤ (112#64 + BitVec.ofNat 64 i.val).toNat) i

theorem Start.first (h : Start c l v u s) :
    (cpu s).mem.readSize .q ((stack u).body + 104#64) = 0 := by
  rw [byteView_read64,h.stores,h.passed.kept.stack]
  simp only [Columns.install,if_true]
  rw [VerifyBlobKzgProofBatch.StackSlots.other _ _ 88#64 104#64 _ (by decide +kernel),
    VerifyBlobKzgProofBatch.StackSlots.same]

theorem Start.retained (h : Start c l v u s) (e : Entry l v u) :
    Retained l v u (cpu s) := by
  have exactFrame := split e.space.room
  have changed : Layout.StackOnly (stack u) (byteView s.mem) (byteView (cpu s).mem) := by
    apply Layout.StackOnly.of_region exactFrame.localValid exactFrame.localIn
    intro q away
    exact h.frame q (Nat.le_trans (by decide : 112 ≤ 200) away)
  obtain ⟨sp,settings,keys,indices,cells,proofs,work,live⟩ := h.keep
  have init := h.passed.kept
  have outside := init.outside.trans changed
  exact ⟨sp.trans init.stack,e.space.transport e.data outside,outside,live.trans init.live,
    settings.trans init.settings,keys.trans init.keys,indices.trans init.indices,cells.trans init.cells,
    proofs.trans init.proofs,work.trans init.work,(stableCount h).trans init.n⟩

structure Initial (c : Context) (l : Layout) (v : Input) (u s : Cpu) : Prop where
  ready : Ready v
  pc : s.rip = c.base + 299#64
  image : Installed c s
  args : Retained l v u s
  columns : ∀ i : Fin 11, (byteView s.mem).read64 ((stack u).body + BitVec.ofNat 64 (8 * i.val)) =
    (Columns.area l v i.val).base
  count : (byteView s.mem).read64 ((stack u).body + 88#64) = 0
  index : s.mem.readSize .q ((stack u).body + 104#64) = 0

theorem Start.initial (h : Start c l v u s) (e : Entry l v u) : Initial c l v u (cpu s) :=
  ⟨h.passed.ready,h.loop,Blocks.keep h.path h.passed.image,h.retained e,
    h.columns e,h.empty e,h.first⟩

#print axioms Start.frame
#print axioms Start.retained
#print axioms Start.initial
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Arrays
