import Proofs.KzgVerifyCellKzgProofBatch.X86SearchPair

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search

open Blocks (Context Installed)
open EthLib.Cryptography.Kzg (KZGCommitment)
open X86
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView)
open Block (out cursor row slot)

structure Cursor (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment)
    (j : Nat) (s : Cpu) : Prop extends Block.At c .test s where
  current : (Block.index s).toNat = j
  count : (Block.count s).toNat = keys.size
  le : j ≤ Lookup.position keys key
  target : canonical (s.rip + 150#64) = true

variable {c : Context} {s t : Cpu} {keys : Array KZGCommitment} {key : KZGCommitment} {j : Nat}

private theorem keep_end (h : Check c s) {a b d : BitVec 64}
    (k : Compared s t a b d (s.rip + 110#64)) :
    Arrays.Keep s (Crypto.ChaCha20.X86_64.execute compareEnd t) := by
  have target : canonical (t.rip + 33#64) = true := by
    rw [k.rip,h.pc,BitVec.add_assoc,BitVec.add_assoc]
    exact h.can
  rw [compare_end _ k.live target]
  exact ⟨k.stack,k.keys,k.index,k.cache,k.stop,k.key,k.entry,k.live.trans h.live.symm⟩

theorem Check.keep (h : Check c s) : Arrays.Keep s (checked s) := by
  rw [checked,code,execute_append]
  exact keep_end h (compare_all s h.live)

theorem Cursor.effect (h : Cursor c keys key j s) :
    let u := out .test s
    u.rip = c.base + BitVec.ofNat 64 (Block.offset (if j < keys.size then .fetch else .insert)) ∧
    Arrays.Keep s u ∧ u.mem = s.mem ∧ cursor u = BitVec.ofNat 64 j ∧
    second u = second s ∧ row u = row s := by
  obtain ⟨pc,keep,memory,cur,k,r⟩ := Block.test_effect s h.live h.target
  refine ⟨?_,keep,memory,?_,k,r⟩
  · rw [pc,h.pc,h.current,h.count,BitVec.add_assoc]
    split <;> rfl
  · rw [cur,← h.current,BitVec.ofNat_toNat]
    simp

theorem Cursor.paired (h : Cursor c keys key j s) (g : Cursor c keys key j t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ log, Path c s log (out .test s) ∧ Path c t log (out .test t) ∧ log.length = 3 :=
  h.toAt.paired g.toAt stack trivial

theorem Cursor.exhausted (h : Cursor c keys key j s) (endOfKeys : ¬ j < keys.size) :
    j = Lookup.position keys key ∧ j = keys.size := by
  have le := h.le
  have bound := Lookup.bound keys key
  omega

#print axioms Check.keep
#print axioms Cursor.effect
#print axioms Cursor.paired
#print axioms Cursor.exhausted
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
