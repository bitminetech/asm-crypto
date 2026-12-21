import Proofs.KzgVerifyCellKzgProofBatch.RISCVSumRegisters

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Sum
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

attribute [local irreducible] args located launch result

open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsPairingCheck (keep_word)

theorem Visit.launched (h : Visit c l v p y u i s) : (launch c s).mem = s.mem := by
  have eq (z : CPU) : (Calls.entered call c.base z).mem = z.mem := by
    simp (config := {decide := true}) [Calls.entered,CPU.put]
  unfold launch
  rw [eq,h.ready.2.1]

#print axioms Visit.launched

theorem Site.word (h : Site c l v p y u i s) (off : Nat) (small : off ≤ 88) :
    (result c s).mem.read64 ((stack u).body + BitVec.ofNat 64 off) =
    s.mem.read64 ((stack u).body + BitVec.ofNat 64 off) := by
  have room := h.visit.fetch.bank.room.space.room
  have valid := Stack.local_valid room
  have fit : off + 8 ≤ (stack u).localFrame.bytes := by change _ ≤ 288; omega
  have sep := regionSlices_disjoint _ off 8 112 32 valid (by omega) (by change _ ≤ 288; decide)
  have same : Unchanged s.mem (result c s).mem (regionSlice (stack u).localFrame off 8) := by
    intro q hit
    refine (h.effect.2.stable q (fun bad => sep q ⟨hit,bad⟩)).trans ?_
    rw [h.visit.launched]
  exact keep_word same (regionSlice_valid _ _ _ valid fit)

theorem Site.bank (h : Site c l v p y u i s) : Clear.Bank l v p u (result c s) :=
  h.visit.fetch.bank.move h.saved.1 (fun off small => h.word off (by omega))

theorem Site.outside (h : Site c l v p y u i s) (q : Address)
    (free : ¬(stack u).full.Contains q) :
    (result c s).mem.cells q = s.mem.cells q := by
  refine (h.effect.2.stable q (fun bad => free (h.visit.space.2.1 q bad))).trans ?_
  rw [h.visit.launched]

#print axioms Site.word
#print axioms Site.bank
#print axioms Site.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Sum
