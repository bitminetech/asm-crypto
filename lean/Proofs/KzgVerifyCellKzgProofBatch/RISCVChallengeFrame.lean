import Proofs.KzgVerifyCellKzgProofBatch.RISCVChallengeDelivered

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof computeVerifyCellKzgProofBatchChallenge)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.RISCV64 (CPU)
open Crypto.Kzg.CellChallenge.RISCV64 (Image)
open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest.RISCV64 (encode)

variable {c : Context} {l : Layout} {v : Input} {s u : CPU} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {image : Image}
  {h : Invocation c l v u p ys ps es s} {outer : Crypto.Baseline.BorrowScope} {j : Delivery image h outer} {xs log : List (List Crypto.RISCV64.Access)} {out : (CPU × Crypto.RISCV64.SailPort.Machine)}

open Crypto.Baseline (Region Address)
open Crypto.BlsMillerLoop (Unchanged Stack)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsPairingCheck (keep_word)

def Held (j : Delivery image h outer) (r : Region) :=
  ∀ q, r.Contains q → outer.protected q ∧ ¬j.child.scope.exclusive q

attribute [local irreducible] launch cpu

theorem Segment.kept (seg : Segment j xs log out) {r : Region} (held : j.Held r) :
    Unchanged (launch c s).mem out.1.mem r := by
  intro q loc
  obtain ⟨protected',away⟩ := held q loc
  have eq := seg.result.keeps q protected' away
  rw [j.machine] at eq
  exact eq

theorem Segment.localFrame (seg : Segment j xs log out) (held : j.Held (stack u).localFrame) :
    Unchanged s.mem out.1.mem (stack u).localFrame := by
  intro q hit
  have room := h.path.done.state.table.room
  have inside := Stack.local_in room.space.room q hit
  have away : ¬(l.scratch v).Contains q := fun bad => room.space.scratch q ⟨inside,bad⟩
  refine (seg.kept held q hit).trans (Eq.trans ?_ (Transcript.frame room p s.mem q
    (fun bad => away ((Transcript.usable room).1.inside q bad))
    (fun bad => away ((Columns.usable room.space.valid room.ready 9 (by decide)).inside q
      ((Transcript.head_valid room).2 q bad)))))
  rw [← h.path.effect.2.1]
  unfold launch
  rfl

theorem Segment.column (seg : Segment j xs log out) (i : Nat) (lt : i < 9)
    (held : j.Held (Columns.area l v i)) : Unchanged s.mem out.1.mem (Columns.area l v i) := by
  intro q hit
  have room := h.path.done.state.table.room
  refine (seg.kept held q hit).trans ((h.path.frame q ?_).trans
    (Transcript.columns room p s.mem i lt q hit))
  exact fun bad => room.space.scratch q ⟨bad,
    (Columns.usable room.space.valid room.ready i (by omega)).inside q hit⟩

theorem Segment.slot (seg : Segment j xs log out) (held : j.Held (stack u).localFrame)
    (off : Nat) (small : off ≤ 112) :
    out.1.mem.read64 ((stack u).body + BitVec.ofNat 64 off) =
      s.mem.read64 ((stack u).body + BitVec.ofNat 64 off) := by
  have room := h.path.done.state.table.room
  have valid : (stack u).localFrame.Valid := by
    rw [← Stack.slice_local]
    exact regionSlice_valid _ _ _ (Stack.valid room.space.room) (by change _ ≤ (stack u).size; unfold Stack.size; omega)
  have fits : off + 8 ≤ (stack u).localFrame.bytes := Nat.le_trans (by omega : off + 8 ≤ 120) room.frame
  apply keep_word _ (regionSlice_valid _ _ _ valid fits)
  exact fun q hit => seg.localFrame held q (regionSlice_inside _ _ _ valid fits q hit)

#print axioms Segment.kept
#print axioms Segment.localFrame
#print axioms Segment.column
#print axioms Segment.slot
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
