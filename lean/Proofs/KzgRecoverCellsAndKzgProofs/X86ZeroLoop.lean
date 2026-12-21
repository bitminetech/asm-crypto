import Proofs.KzgRecoverCellsAndKzgProofs.X86ZeroIter

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Clear
open X86 Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed)
open Crypto.Baseline (Address)

open Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Clear (repeatByte family writes empty store)
variable {site : Site} {c : Context} {s t : Cpu} {q : Address} {n : Nat}

def events (site : Site) (c : Context) (q : Address) : Nat → List Event
  | 0 => [(c.base + BitVec.ofNat 64 site.loop,repeatByte,[])]
  | n+1 => (c.base + BitVec.ofNat 64 site.loop,repeatByte,[⟨true,q,1⟩]) :: events site c (q+1#64) n

theorem length (site : Site) (c : Context) (q : Address) (n : Nat) : (events site c q n).length = n+1 := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => rw [events,List.length_cons,ih]

structure Result (site : Site) (c : Context) (q : Address) (n : Nat) (s t : Cpu) : Prop where
  path : Path c s (events site c q n) t
  keep : Transform.Keep s t
  data : Crypto.Kzg.VerifyCellKzgProofBatch.Totals.Clear q n (byteView s.mem) (byteView t.mem)
  pc : t.rip = c.base + site.after
  live : t.ms = none
  df : t.flags.df = false

theorem Cursor.exit (h : Cursor site c q 0 s) : Result site c q 0 s (X86.step repeatByte s) := by
  have zero : s.regs.get .rcx = 0#64 := BitVec.eq_of_toNat_eq h.count
  have step : Path c s (events site c q 0) (X86.step repeatByte s) := by
    have w : writes s = [] := by rw [writes,if_pos zero]
    rw [events,← h.pc]
    have grant : PermittedAccesses c.auth s repeatByte (writes s) := by
      rw [w]
      refine ⟨?_,by simp⟩
      rw [h.pc]
      exact h.fetch
    simpa only [w] using replay h.pc h.image h.live grant
  rw [empty s h.live zero] at step ⊢
  refine ⟨step,by simp [Transform.Keep],Crypto.Kzg.VerifyCellKzgProofBatch.Totals.Clear.empty _ _,?_,h.live,h.df⟩
  dsimp only
  rw [h.pc,BitVec.add_assoc]
  rfl

theorem Cursor.complete (h : Cursor site c q n s) : ∃ t, Result site c q n s t := by
  induction n generalizing s q with
  | zero => exact ⟨_,h.exit⟩
  | succ n ih =>
    obtain ⟨u,tail⟩ := ih h.advance
    refine ⟨u,?_,h.effect.1.trans tail.keep,?_,tail.pc,tail.live,tail.df⟩
    · exact h.step.append tail.path
    · have fit : 1 + n < 2^64 := by rw [Nat.add_comm,← h.count]; exact BitVec.isLt _
      have clear := h.effect.2.extend tail.data fit
      rwa [Nat.add_comm] at clear

theorem Cursor.paired (h : Cursor site c q n s) (g : Cursor site c q n t) :
    ∃ m k, Result site c q n s m ∧ Result site c q n t k ∧ (events site c q n).length = n+1 := by
  obtain ⟨m,first⟩ := h.complete
  obtain ⟨k,second⟩ := g.complete
  exact ⟨m,k,first,second,length _ _ _ _⟩

#print axioms length
#print axioms Cursor.exit
#print axioms Cursor.complete
#print axioms Cursor.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Clear
