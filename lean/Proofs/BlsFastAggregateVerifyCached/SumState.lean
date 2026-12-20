import Proofs.BlsFastAggregateVerifyCached.Infinity

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.Baseline (Address Region)
open Crypto.BlsHashToG2Point (Input)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.BlsAggregateKeys (install literal)
open Crypto.BlsG1Double (pointValue coordinates)
open Crypto.BlsFp2Mul (fieldRegion read_field_agree fieldValue)
open Crypto.BlsPairingCheck (outside_store read_stored keep_word)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open EthLib.Cryptography.Bls.Signatures (DST)
open EthLib.Cryptography.Bls (Fp G1)

variable {l : Layout} {k : Stack} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {m n u : Arm64.Memory} {one : Address} {keys : KeyTable} {old : Cache}

structure Constant (l : Layout) (k : Stack) (m : Arm64.Memory) (one : Address) : Prop where
  valid : (fieldRegion one).Valid
  apart : k.full.Disjoint (fieldRegion one)
  output : l.out.Disjoint (fieldRegion one)
  value : literal m one

theorem Constant.window (h : Constant l k m one) (v : Space l k msg dst)
    (off len : Nat) (room : off + len ≤ 288) :
    (regionSlice k.localFrame off len).Valid ∧
    (regionSlice k.localFrame off len).Disjoint (fieldRegion one) := by
  have fits : off + len ≤ k.localFrame.bytes := room.trans v.localRoom
  exact ⟨regionSlice_valid _ _ _ v.local_valid fits,fun p hit =>
    h.apart p ⟨Stack.local_in v.room p (regionSlice_inside _ _ _ v.local_valid fits p hit.1),hit.2⟩⟩

theorem Constant.kept (h : Constant l k m one) (v : Space l k msg dst)
    (pre : Frame k m n) (post : Frame k (n.write64 l.output 0) u) : literal u one := by
  have eq : ∀ p, (fieldRegion one).Contains p → u.cells p = m.cells p := by
    intro p hp
    have away := fun x => h.apart p ⟨x,hp⟩
    exact (post.outside p away).trans ((outside_store _ _ v.valid.output p
      (fun y => h.output p ⟨y,hp⟩)).trans (pre.outside p away))
  unfold literal fieldValue
  rw [read_field_agree one h.valid eq]
  exact h.value

structure SumState (l : Layout) (k : Stack) (m : Arm64.Memory)
    (keys : KeyTable) (c : Cache) (p : G1 Fp) (s : Arm64.Memory) : Prop where
  acc : pointValue s k.body = coordinates p
  table : l.table.Encoding keys c s
  zero : s.read64 l.output = 0
  effect : Effect l k m s

theorem Frame.output (h : Frame k m n) (v : Space l k msg dst) :
    n.read64 l.output = m.read64 l.output :=
  keep_word (fun p z => h.outside p (fun x => v.out p ⟨x,z⟩)) v.valid.output

theorem Constant.seed (h : Constant l k m one) (v : Space l k msg dst)
    (e : l.table.Encoding keys old m)
    (pre : Frame k m n) (post : Frame k (n.write64 l.output 0) u) :
    SumState l k m keys old G1.zero (install u k.body one) := by
  have fit := Nat.le_trans (show 144 ≤ 288 by decide) v.localRoom
  have f := (v.installs one u).frame fit v.room
  have g := post.trans f
  refine ⟨v.infinity h.valid h.apart (h.kept v pre post),?_,?_,?_⟩
  · exact g.preserved v (v.valid.clear_table (pre.preserved v e))
  · rw [g.output v,read_stored]
  · exact ((pre.effect l).trans (v.clear n)).trans (g.effect l)

theorem constant_first (t : Table) : (t.index 0).base = t.list.base + BitVec.ofNat 64 t.start := by
  simp [Table.index,regionSlice]

#print axioms Constant.window
#print axioms Constant.kept
#print axioms Frame.output
#print axioms Constant.seed
#print axioms constant_first

end Crypto.BlsFastAggregateVerifyCached
