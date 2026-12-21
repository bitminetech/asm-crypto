import Proofs.KzgVerifyCellKzgProofBatch.X86ChallengeDelivered

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge.Delivery
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof computeVerifyCellKzgProofBatchChallenge)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.BatchImages (CellRoutine)
open X86 (Cpu)
open Crypto.Kzg.CellChallenge.X86_64 (Image)
open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

variable {c : Context} {l : Layout} {v : Input} {s u : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {image : Image}
  {h : Invocation c l v u p ys ps es s} {outer : Crypto.Baseline.BorrowScope} {j : Delivery image h outer} {xs log : List Crypto.X86_64.Event} {out : Cpu}

open Crypto.Baseline (Region Address)
open Crypto.BlsMillerLoop (Unchanged Stack)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsPairingCheck (keep_word)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

def Held (j : Delivery image h outer) (r : Region) :=
  ∀ q, r.Contains q → outer.protected q ∧ ¬j.child.scope.exclusive q

attribute [local irreducible] launch cpu

theorem Segment.kept (seg : Segment j xs log out) {r : Region} (held : j.Held r) :
    Unchanged (byteView (launch c s).mem) (byteView out.mem) r := by
  intro q loc
  obtain ⟨protected',away⟩ := held q loc
  exact congrArg (fun b => some (none,b)) (seg.keeps q protected' away)

theorem Segment.localFrame (seg : Segment j xs log out) (held : j.Held (stack u).localFrame) :
    Unchanged (byteView s.mem) (byteView out.mem) (stack u).localFrame := by
  intro q hit
  have room := h.path.done.state.table.room
  have inside := Stack.local_in room.space.room q hit
  have away : ¬(l.scratch v).Contains q := fun bad => room.space.scratch q ⟨inside,bad⟩
  refine (seg.kept held q hit).trans (Eq.trans ?_ (Transcript.frame room p (byteView s.mem) q
    (fun bad => away ((Transcript.usable room).1.inside q bad))
    (fun bad => away ((Columns.usable room.space.valid room.ready 9 (by decide)).inside q
      ((Transcript.head_valid room).2 q bad)))))
  rw [← h.path.effect.2.1]
  have valid : (stack u).returnSlot.Valid := by
    rw [← Stack.slice_link]
    exact regionSlice_valid _ _ _ (Stack.valid room.space.room) (by change 3688 + 8 ≤ 3944; decide)
  unfold launch
  simp only [Calls.entered,h.path.effect.1.1,h.path.done.state.bind.sp,byteView_write64]
  apply Crypto.ARM64.Imported.write64_cells_outside _ (stack u).child
  apply Crypto.ARM64.Imported.caller_outside_delta _ valid
  exact fun bad => Stack.link_local room.space.room q ⟨bad,hit⟩

theorem Segment.column (seg : Segment j xs log out) (i : Nat) (lt : i < 9)
    (held : j.Held (Columns.area l v i)) : Unchanged (byteView s.mem) (byteView out.mem) (Columns.area l v i) := by
  intro q hit
  have room := h.path.done.state.table.room
  refine (seg.kept held q hit).trans ((h.path.frame q ?_).trans
    (Transcript.columns room p (byteView s.mem) i lt q hit))
  exact fun bad => room.space.scratch q ⟨bad,
    (Columns.usable room.space.valid room.ready i (by omega)).inside q hit⟩

theorem Segment.slot (seg : Segment j xs log out) (held : j.Held (stack u).localFrame)
    (off : Nat) (small : off ≤ 112) :
    (byteView out.mem).read64 ((stack u).body + BitVec.ofNat 64 off) =
      (byteView s.mem).read64 ((stack u).body + BitVec.ofNat 64 off) := by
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
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge.Delivery
