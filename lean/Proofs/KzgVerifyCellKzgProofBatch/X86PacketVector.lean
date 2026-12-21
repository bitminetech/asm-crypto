import Proofs.KzgVerifyCellKzgProofBatch.X86PacketFresh

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 28000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
open X86 Crypto.Baseline
open Blocks (Context Installed)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.ChaCha20.X86_64 (execute accessed)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Sum.VectorCopy (Walk)
open Crypto.Kzg.ShiftVals.X86_64
open private copyPair copy_pair_memory from Proofs.KzgShiftVals.X86Copy

def vectors (s : Cpu) (n : Nat) := execute (moves n) s

theorem vectors_step (s : Cpu) (n : Nat) (live : (vectors s n).ms = none) :
    vectors s (n+1) = copyPair (vectors s n) (shifted (src (vectors s n)) n)
      (shifted (dst (vectors s n)) n) 18 := by
  rw [← pair_effect _ _ live,vectors,moves,execute,List.foldl_append]
  rfl

theorem vectors_regs (s : Cpu) (live : s.ms = none) (n : Nat) :
    let t := vectors s n
    Arrays.Keep s t ∧ t.rip = s.rip + BitVec.ofNat 64 (18*n) ∧ t.ms = none ∧
    src t = src s ∧ dst t = dst s := by
  induction n with
  | zero =>
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,by simp [vectors,moves,execute],live,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨keep,pc,ok,a,b⟩ := ih
    simp only [vectors_step s n ok]
    refine ⟨keep.trans ?_,?_,?_,?_,?_⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · change (vectors s n).rip + 18#64 = _
      rw [pc,BitVec.add_assoc,Nat.mul_succ,BitVec.ofNat_add]
    · exact ok
    · exact a
    · exact b

theorem vectors_memory (s : Cpu) (live : s.ms = none)
    (h : Separate (src s) (dst s) 36) (n : Nat) (fit : n ≤ 18) :
    byteView (vectors s n).mem = copyWords (byteView s.mem) (dst s) (src s) (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨_,_,ok,a,b⟩ := vectors_regs s live n
    have eq (p : Val) : shifted p n = p + BitVec.ofNat 64 (8*(2*n)) := by
      rw [shifted,← Nat.mul_assoc]
    have more (p : Val) : shifted p n + 8#64 = p + BitVec.ofNat 64 (8*(2*n+1)) := by
      rw [eq,BitVec.add_assoc,Nat.mul_succ,BitVec.ofNat_add]
    rw [vectors_step _ _ ok,a,b,copy_pair_memory,byteView_write64,byteView_write64,
      byteView_read64,byteView_read64,ih (by omega),more,more,eq,eq,
      h.fresh _ (by omega) (by omega),h.fresh _ (by omega) (by omega),Nat.mul_succ]
    rfl

#print axioms vectors_step
#print axioms vectors_regs
#print axioms vectors_memory
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
