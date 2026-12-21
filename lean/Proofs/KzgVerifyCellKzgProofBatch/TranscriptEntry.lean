import Proofs.KzgVerifyCellKzgProofBatch.TranscriptStack

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Transcript
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.BlsPairingCheck (keep_word)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open CellChallenge (Entry scratchBytes scratch_size)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Table (Prefix Room)

variable {l : Layout} {v : Input} {p : Prefix} {es : Array Entry} {k : Stack}
  {m n : Arm64.Memory} {ys : Array CosetEvals} {ps : Array KZGProof}

theorem Content.fit (h : Content v p ys ps es) (r : Room l v k)
    (le : p.size ≤ v.commitments.size) :
    (⟨(Columns.area l v 9).base,scratchBytes p.keys.size es.size⟩ : Region).Valid ∧
    8 ≤ scratchBytes p.keys.size es.size := by
  have less := p.sizes.1.trans le
  have avail := (Columns.usable r.space.valid r.ready 9 (by decide)).valid
  have space : 0 + scratchBytes p.keys.size es.size ≤ (Columns.area l v 9).bytes := by
    change _ ≤ 112 + 2160 * v.commitments.size
    rw [scratch_size,h.count]
    omega
  refine ⟨?_,by rw [scratch_size];omega⟩
  simpa only [regionSlice,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using
    regionSlice_valid _ _ _ avail space

theorem transfer_header (r : Room l v k) (a : Header l v p es m)
    (keep : Layout.StackOnly k m n) : Header l v p es n := by
  have usable := (usable r).1
  have same : Unchanged m n (record l v) :=
    (r.space.unpublished keep).2.1.sub usable.inside
  intro i
  have fits : 8 * i.val + 8 ≤ (record l v).bytes := by change _ ≤ 56; omega
  have eq : (layout l v p es).base = (record l v).base := (record_base l v).symm
  refine Eq.trans ?_ (a i)
  rw [eq]
  exact keep_word (same.sub (regionSlice_inside _ _ _ usable.valid fits))
    (regionSlice_valid _ _ _ usable.valid fits)

theorem Content.entry (h : Content v p ys ps es) (s : Table.State l v k p m)
    (mapped : v.capacity ≤ 2^62) (keep : Layout.StackOnly k (prepare l v p m) n) :
    Prepared l v p ys ps es n := by
  have base := h.prepared s mapped
  have raw := s.room.space.transport (sources s.room p s.data) keep
  have stable (i : Nat) (lt : i < 9) : Unchanged (prepare l v p m) n (Columns.area l v i) :=
    (s.room.space.unpublished keep).2.1.sub
      (Columns.usable s.room.space.valid s.room.ready i (by omega)).inside
  have stored := s.stored.keep s.room
    ((columns s.room p m 0 (by decide)).trans (stable 0 (by decide)))
    ((columns s.room p m 1 (by decide)).trans (stable 1 (by decide)))
  refine ⟨h,h.encoded raw stored (transfer_header s.room base.encoded.header keep),?_,base.bound⟩
  have same : Unchanged (prepare l v p m) n (head l v) := by
    have col : Unchanged (prepare l v p m) n (Columns.area l v 9) :=
      (s.room.space.unpublished keep).2.1.sub
        (Columns.usable s.room.space.valid s.room.ready 9 (by decide)).inside
    exact col.sub (head_valid s.room).2
  have valid := (head_valid s.room).1
  have eq : head l v = ⟨(Columns.area l v 9).base,8⟩ :=
    congrArg (fun a => Region.mk a 8) (head_base l v)
  rw [eq] at valid same
  rw [keep_word same valid,base.size]

#print axioms Content.fit
#print axioms transfer_header
#print axioms Content.entry
end Crypto.Kzg.VerifyCellKzgProofBatch.Transcript
