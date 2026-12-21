import Proofs.KzgVerifyCellKzgProofBatch.TranscriptSpace

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Transcript
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.BlsPairingCheck (keep_word outside_store)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open CellChallenge (Entry scratchWord scratchBytes scratch_exact)
open Table (Prefix Room)
open VerifyBlobKzgProofBatch.StackSlots (same)

def words (l : Layout) (v : Input) (p : Prefix) : Nat → Address
  | 0 => BitVec.ofNat 64 p.keys.size
  | 1 => (Columns.area l v 0).base
  | 2 => BitVec.ofNat 64 v.commitments.size
  | 3 => (Columns.area l v 1).base
  | 4 => BatchImages.IndexCheck.data l.indices (.cell v)
  | 5 => (l.cells.payload 2048 v.cells.size).base
  | _ => (l.proofs.payload 48 v.proofs.size).base

def install (l : Layout) (v : Input) (p : Prefix) (m : Arm64.Memory) :=
  writeWords m (record l v).base (words l v p) 7

def capacity (v : Input) (p : Prefix) :=
  scratchWord (BitVec.ofNat 64 p.keys.size) (BitVec.ofNat 64 v.commitments.size)

def prepare (l : Layout) (v : Input) (p : Prefix) (m : Arm64.Memory) :=
  (install l v p m).write64 (Columns.area l v 9).base (capacity v p)

variable {l : Layout} {v : Input} {p : Prefix} {es : Array Entry} {k : Stack} {m : Arm64.Memory}

theorem counts (l : Layout) (v : Input) (p : Prefix) (m : Arm64.Memory) :
    (install l v p m).read64 (record l v).base = BitVec.ofNat 64 p.keys.size ∧
    (install l v p m).read64 ((record l v).base + 16) = BitVec.ofNat 64 v.commitments.size := by
  have word := writeWords_word m (record l v).base (words l v p) 7
  exact ⟨by simpa [install,words] using word 0 (by decide) (by decide),
    word 2 (by decide) (by decide)⟩

theorem install_frame (h : Room l v k) (p : Prefix) (m : Arm64.Memory) (q : Address)
    (away : ¬(record l v).Contains q) : (install l v p m).cells q = m.cells q :=
  writeWords_outside _ _ _ _ _ (caller_outside_delta _ (usable h).1.valid q away)

theorem last_frame (h : Room l v k) (p : Prefix) (m : Arm64.Memory) (q : Address)
    (away : ¬(head l v).Contains q) :
    (prepare l v p m).cells q = (install l v p m).cells q := by
  have valid := (head_valid h).1
  have eq : head l v = ⟨(Columns.area l v 9).base,8⟩ :=
    congrArg (fun a => Region.mk a 8) (head_base l v)
  rw [eq] at valid away
  exact outside_store _ _ valid q away

theorem frame (h : Room l v k) (p : Prefix) (m : Arm64.Memory) (q : Address)
    (a : ¬(record l v).Contains q) (b : ¬(head l v).Contains q) :
    (prepare l v p m).cells q = m.cells q :=
  (last_frame h p m q b).trans (install_frame h p m q a)

theorem header (h : Room l v k) (p : Prefix) (m : Arm64.Memory)
    (n : es.size = v.commitments.size) : Header l v p es (prepare l v p m) := by
  intro i
  have keep : Unchanged (install l v p m) (prepare l v p m) (record l v) :=
    fun q loc => last_frame h p m q (fun hit => apart h q ⟨loc,hit⟩)
  have fits : 8 * i.val + 8 ≤ (record l v).bytes := by change _ ≤ 56; omega
  have valid : (record l v).Valid := (usable h).1.valid
  have eq : (layout l v p es).base = (record l v).base := (record_base l v).symm
  rw [eq,keep_word (keep.sub (regionSlice_inside _ _ _ valid fits))
    (regionSlice_valid _ _ _ valid fits),install,writeWords_word _ _ _ _ _ i.isLt (by decide)]
  simp only [CellChallenge.RequestLayout.header,layout,args,Array.size_map,n]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl

theorem sized (l : Layout) (v : Input) (p : Prefix) (m : Arm64.Memory)
    (bound : 48 + 48*p.keys.size + 2112*v.commitments.size < 2^61) :
    ((prepare l v p m).read64 (Columns.area l v 9).base).toNat =
      scratchBytes p.keys.size v.commitments.size := by
  rw [prepare,same,capacity,scratch_exact _ _ bound]

#print axioms counts
#print axioms frame
#print axioms header
#print axioms sized
end Crypto.Kzg.VerifyCellKzgProofBatch.Transcript
