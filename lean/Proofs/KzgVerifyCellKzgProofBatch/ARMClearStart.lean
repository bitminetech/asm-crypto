import Proofs.KzgVerifyCellKzgProofBatch.ARMClearIndex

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
open Table (Prefix Room)
open Totals (Batch area)
open Combination (word)

variable {v : Input} {l : Layout} {p : Prefix} {a : Values} {u w : State} {log : Events}

structure Start (c : Context) (q : Address) (n : Nat) (s : State) : Prop where
  pc : s.pc = c.base + 836#64
  image : Installed c s
  count : word s 88 = BitVec.ofNat 64 n
  dest : word s 48 = q
  fit : 32*n < 2^64
  live : s.status = .Running
  read : Read s

attribute [local irreducible] setup index

theorem Start.scale (h : Start c q n s) :
    word s 88 <<< 5 = BitVec.ofNat 64 (32*n) := by
  rw [h.count,BitVec.ofNat_mul]
  bv_omega

theorem Start.path (h : Start c q n s) :
    Path c s (decodedEvents (code .setup) s) (setup s) := by
  have live := (setup_effect s h.read).1.2.2.2.2.2.2.2.2.2.trans h.live
  unfold setup at live ⊢
  exact replay .setup s h.pc h.image live

theorem Start.cursor (h : Start c q n s) : Cursor c q (4*n) (setup s) := by
  have bound : (word s 88 <<< 5).toNat = 32*n := by
    rw [h.scale,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h.fit]
  obtain ⟨keep,_,dst,count,pc⟩ := setup_effect s h.read
  refine ⟨?_,Blocks.keep h.path h.image,keep.2.2.2.2.2.2.2.2.2.trans h.live,dst.trans h.dest,?_⟩
  · have empty : word s 88 <<< 5 = 0#64 ↔ 4*n = 0 := by
      constructor
      · intro z
        rw [z] at bound
        change 0 = 32*n at bound
        omega
      · intro z
        apply BitVec.eq_of_toNat_eq
        rw [bound]
        change 32*n = 0
        omega
    rw [pc,h.pc,if_congr empty rfl rfl]
    split <;> simp [BitVec.add_assoc]
  · rw [count,bound]
    omega

theorem Start.effect (h : Start c q n s) :
    Arrays.Keep s (setup s) ∧ (setup s).mem = s.mem :=
  ⟨(setup_effect s h.read).1,(setup_effect s h.read).2.1⟩

#print axioms Start.scale
#print axioms Start.path
#print axioms Start.cursor
#print axioms Start.effect
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Clear
