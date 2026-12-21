import Proofs.KzgRecoverCellsAndKzgProofs.ARMOrderPaired

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Ascending
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path Retained Passed Preserved)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Ascending

open Blocks (Screen ScreenPath Stopped)

structure Plan (c : Context) (l : Layout) (v : Input) (s : State) : Prop where
  screen : Screen c l v s
  order : ∀ t, Passed c l v s t → Access c l v s

variable {c : Context} {l : Layout} {v : Input} {u w s t : State} {i : Nat}

theorem append {xs ys} (h : ScreenPath c v s xs t) (g : Path c t ys u) :
    ScreenPath c v s (xs ++ ys) u := by
  cases h with
  | early run => exact .early (run.append g)
  | scan entry check resume =>
    rw [List.append_assoc]
    exact .scan entry check (resume.append g)

/-- From the exported entry through the first validation loop, or the full
return path for any failure before parsing the cells. -/
theorem Plan.paired (h : Plan c l v u) (g : Plan c l v w)
    (sp : u.sp = w.sp)
    (link : u.readReg64 .lr = w.readReg64 .lr) (lu : u.status = .Running) (lw : w.status = .Running) :
    ∃ a b xs, ScreenPath c v u xs a ∧ ScreenPath c v w xs b ∧ xs.length ≤ 14 * v.indices.length + 84 ∧
      ((Stopped u a v ∧ Stopped w b v) ∨ (Ordered c l v u a ∧ Ordered c l v w b)) := by
  obtain ⟨s,t,xs,left,right,n,out⟩ := h.screen.paired g.screen sp link lu lw
  rcases out with bad | ⟨one,two⟩
  · exact ⟨s,t,xs,left,right,by omega,.inl bad⟩
  obtain ⟨a,b,ys,p,q,m,choice⟩ := Ascending.paired (h.order _ one) (g.order _ two) one two sp link
  exact ⟨_,_,_,append left p,append right q,by rw [List.length_append]; omega,choice⟩

#print axioms append
#print axioms Plan.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Ascending
