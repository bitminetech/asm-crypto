import Proofs.KzgVerifyCellKzgProofBatch.ARMArrayMemory

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Arrays

open Blocks (Context Installed Retained)
open Crypto.Kzg.VerifyBlobKzgProofBatch.StackSlots (Preserved)
open Arm64

variable {c : Context} {l : Layout} {v : Input} {u s : State}

attribute [local irreducible] cpu

theorem Start.frame (h : Start c l v u s) :
    Preserved (stack u).body 112 s.mem (cpu s).mem := by
  rw [h.stores,h.passed.kept.stack]
  exact Columns.outside _ _ _ _ _

theorem Start.retained (h : Start c l v u s) (e : Entry l v u) :
    Retained l v u (cpu s) := by
  have exactFrame := split e.space.room
  have changed : Layout.StackOnly (stack u) s.mem (cpu s).mem := by
    apply Layout.StackOnly.of_region exactFrame.localValid exactFrame.localIn
    intro q away
    exact h.frame q (Nat.le_trans (by decide : 112 ≤ 144) away)
  obtain ⟨sp,settings,keys,indices,cells,proofs,work,result,n,live⟩ := h.keep
  have init := h.passed.kept
  have outside := init.outside.trans changed
  exact ⟨sp.trans init.stack,e.space.transport e.data outside,outside,live.trans init.live,
    settings.trans init.settings,keys.trans init.keys,indices.trans init.indices,cells.trans init.cells,
    proofs.trans init.proofs,work.trans init.work,result.trans init.result,n.trans init.n⟩

structure Initial (c : Context) (l : Layout) (v : Input) (u s : State) : Prop where
  ready : Ready v
  pc : s.pc = c.base + 292#64
  image : Installed c s
  args : Retained l v u s
  columns : ∀ i : Fin 11, s.mem.read64 ((stack u).body + BitVec.ofNat 64 (8 * i.val)) =
    (Columns.area l v i.val).base
  count : s.mem.read64 ((stack u).body + 88#64) = 0
  index : s.readReg64 .x27 = 0

theorem Start.initial (h : Start c l v u s) (e : Entry l v u) : Initial c l v u (cpu s) :=
  ⟨h.passed.ready,h.loop,Blocks.keep h.path h.passed.image,h.retained e,
    h.columns e,h.empty e,h.finish.2.2.1⟩

#print axioms Start.frame
#print axioms Start.retained
#print axioms Start.initial
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Arrays
