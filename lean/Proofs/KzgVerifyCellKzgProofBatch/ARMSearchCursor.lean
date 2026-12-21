import Proofs.KzgVerifyCellKzgProofBatch.ARMSearchPair

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Block (out cursor row slot)

structure Cursor (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment)
    (j : Nat) (s : State) : Prop extends Block.At c .test s where
  current : (Block.index s).toNat = j
  count : (Block.count s).toNat = keys.size
  le : j ≤ Lookup.position keys key

variable {c : Context} {s t : State} {keys : Array KZGCommitment} {key : KZGCommitment} {j : Nat}

private theorem keep_end {a b d : BitVec 64}
    (k : Compared s t a b d 84#64) :
    Arrays.Keep s (runDecoded compareEnd t) := by
  rw [compare_end]
  exact ⟨k.stack,k.keys,k.index,k.bound,k.cache,k.signature,k.work,k.output,k.remaining,k.live⟩

theorem Check.keep (h : Check c s) : Arrays.Keep s (checked s) := by
  rw [checked,code,run_append]
  exact keep_end (compare_all s h.left h.right)

theorem Cursor.effect (h : Cursor c keys key j s) :
    let u := out .test s
    u.pc = c.base + BitVec.ofNat 64 (Block.offset (if j < keys.size then .fetch else .insert)) ∧
    Arrays.Keep s u ∧ u.mem = s.mem ∧ cursor u = BitVec.ofNat 64 j ∧
    second u = second s ∧ row u = row s := by
  obtain ⟨pc,keep,memory,cur,k,r⟩ := Block.test_effect s h.aligned h.rights.1 h.rights.2
  refine ⟨?_,keep,memory,?_,k,r⟩
  · rw [pc,h.pc,h.current,h.count,BitVec.add_assoc]
    split <;> rfl
  · rw [cur,← h.current,BitVec.ofNat_toNat]
    simp

theorem Cursor.paired (h : Cursor c keys key j s) (g : Cursor c keys key j t)
    (stack : s.sp = t.sp) :
    ∃ log, Path c s log (out .test s) ∧ Path c t log (out .test t) ∧ log.length = 4 :=
  h.toAt.paired g.toAt stack trivial (h.effect.1.trans g.effect.1.symm)

theorem Cursor.exhausted (h : Cursor c keys key j s) (endOfKeys : ¬ j < keys.size) :
    j = Lookup.position keys key ∧ j = keys.size := by
  have le := h.le
  have bound := Lookup.bound keys key
  omega

#print axioms Check.keep
#print axioms Cursor.effect
#print axioms Cursor.paired
#print axioms Cursor.exhausted
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search
