import Proofs.KzgRecoverCellsAndKzgProofs.ARMMoveIter

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Move
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Transform (Keep)
open Blocks (Context Installed Path)
open Transfer (Fits)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsG1Neg (copiedMemory)

variable {site : Site} {c : Context} {p q : Address} {n : Nat} {s t : State}

theorem tailFits (h : Fits p q (16*(n+1))) :
    Fits (p+16#64) (q+16#64) (16*n) := by
  have nlt := h.limit
  have fit : 16 + 16*n ≤ 16*(n+1) := by omega
  exact ⟨regionSlice_valid _ 16 _ h.srcValid fit,regionSlice_valid _ 16 _ h.dstValid fit,
    fun x hit => h.separate x ⟨regionSlice_inside _ 16 _ h.srcValid fit x hit.1,
      regionSlice_inside _ 16 _ h.dstValid fit x hit.2⟩,by omega⟩

theorem pairStep (h : Fits p q (16*(n+1))) (m : Memory) :
    copiedMemory (2*n) (pair m p q) (p+16#64) (q+16#64) =
      copiedMemory (2*(n+1)) m p q := by
  have read : (m.write64 q (m.read64 p)).read64 (p+8#64) = m.read64 (p+8#64) := by
    apply read64_eq_of_cells
    intro i
    apply write64_cells_outside
    rw [BitVec.add_assoc,show 8#64 = BitVec.ofNat 64 8 from rfl,← BitVec.ofNat_add]
    exact Nat.le_trans (by omega) (h.apart (8 + i.val) (by omega))
  rw [Nat.mul_succ,copiedMemory,copiedMemory,read,BitVec.add_assoc,BitVec.add_assoc]
  rfl

def supply (site : Site) : Nat → State → Prop
  | 0, _ => True
  | n+1,s => Permit site s ∧ supply site n (tick site s)

structure Cursor (site : Site) (c : Context) (p q : Address) (n : Nat) (s : State) : Prop where
  pc : s.pc = c.base + (if n = 0 then site.after else BitVec.ofNat 64 site.loop)
  image : Installed c s
  live : s.status = .Running
  src : source site s = p
  dst : dest site s = q
  count : (left site s).toNat = n
  fit : Fits p q (16*n)

attribute [local irreducible] tick

theorem Cursor.path (h : Cursor site c p q (n+1) s) (g : supply site (n+1) s) :
    Path c s (decodedEvents (iteration site) s) (tick site s) := by
  rw [supply] at g
  have live := (effect site s g.1).1.2.2.2.2.2.2.2.2.2.trans h.live
  unfold tick at live ⊢
  exact replay site _ (by simpa using h.pc) h.image live

theorem Cursor.next (h : Cursor site c p q (n+1) s) (g : supply site (n+1) s) :
    Cursor site c (p+16#64) (q+16#64) n (tick site s) ∧ supply site n (tick site s) ∧
    Keep s (tick site s) ∧ ((tick site s).readReg64 .x27 = s.readReg64 .x27 ∧
      (tick site s).readReg64 .x28 = s.readReg64 .x28) ∧ (tick site s).mem = pair s.mem p q := by
  have path := h.path g
  rw [supply] at g
  obtain ⟨keep,reg,mem,src,dst,rem,loc⟩ := effect site s g.1
  rw [h.src] at mem src
  rw [h.dst] at mem dst
  have count : (left site s - 1#64).toNat = n := by
    have := (left site s).isLt
    have := h.count
    rw [BitVec.toNat_sub]
    simp only [show (1#64).toNat = 1 by decide]
    omega
  have test : left site s - 1#64 = 0#64 ↔ n = 0 := by
    rw [← BitVec.toNat_inj,count]
    rfl
  refine ⟨⟨?_,Blocks.keep path h.image,keep.2.2.2.2.2.2.2.2.2.trans h.live,src,dst,
    by rw [rem,count],tailFits h.fit⟩,g.2,keep,reg,mem⟩
  rw [loc,h.pc,if_neg (Nat.succ_ne_zero n),if_congr test rfl rfl]
  split <;> simp [Site.after,BitVec.add_assoc]

#print axioms tailFits
#print axioms pairStep
#print axioms Cursor.path
#print axioms Cursor.next
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Move
