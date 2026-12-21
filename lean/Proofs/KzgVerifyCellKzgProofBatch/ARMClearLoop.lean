import Proofs.KzgVerifyCellKzgProofBatch.ARMClearCursor

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Clear
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {s t : State} {q : Address} {n : Nat}
open Crypto.Kzg.G1Lincomb.ARM64 (Events)

structure Result (c : Context) (q : Address) (n : Nat) (s : State) (log : Events) (t : State) : Prop where
  path : Path c s log t
  keep : Arrays.Keep s t
  data : Totals.Clear q (8*n) s.mem t.mem
  pc : t.pc = c.base + 864#64
  live : t.status = .Running
  length : log.length = 3*n

attribute [local irreducible] tick

theorem Cursor.exit (h : Cursor c q 0 s) : Result c q 0 s [] s := by
  exact ⟨.nil _ h.live,by simp [Arrays.Keep],Totals.Clear.empty _ _,h.pc,h.live,rfl⟩

theorem Cursor.prepend {f : State} {log : Events}
    (h : Cursor c q (n+1) s) (a : supply c (n+1) s)
    (tail : Result c (q+8#64) n (tick s) log f) :
    Result c q (n+1) s (decodedEvents (code .iter) s ++ log) f := by
  obtain ⟨_,_,keep,mem⟩ := h.next a
  refine ⟨(h.path a).append tail.path,keep.trans tail.keep,?_,tail.pc,tail.live,?_⟩
  · have fit : 8 + 8*n < 2^64 := by
      have := h.count
      have := (left s).isLt
      omega
    rw [show 8*(n+1) = 8 + 8*n by omega]
    exact mem.extend tail.data fit
  · rw [List.length_append,tail.length]
    change 3 + 3*n = _
    omega

theorem Cursor.paired (h : Cursor c q n s) (g : Cursor c q n t)
    (a : supply c n s) (b : supply c n t) (sp : s.sp = t.sp) :
    ∃ log m k, Result c q n s log m ∧ Result c q n t log k := by
  induction n generalizing q s t with
  | zero => exact ⟨_,_,_,h.exit,g.exit⟩
  | succ n ih =>
    have one := h.next a
    have two := g.next b
    obtain ⟨log,m,k,first,second⟩ := ih one.1 two.1 one.2.1 two.2.1
      (one.2.2.1.1.trans (sp.trans two.2.2.1.1.symm))
    have eq := tick_trace s t (by rw [supply] at a; exact a.1) (by rw [supply] at b; exact b.1)
      (h.pc.trans g.pc.symm) sp (h.dst.trans g.dst.symm)
      (BitVec.eq_of_toNat_eq (h.count.trans g.count.symm))
    refine ⟨_,m,k,h.prepend a first,?_⟩
    rw [eq]
    exact g.prepend b second

#print axioms Cursor.exit
#print axioms Cursor.prepend
#print axioms Cursor.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Clear
