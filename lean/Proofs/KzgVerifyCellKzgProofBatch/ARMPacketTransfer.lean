import Proofs.KzgVerifyCellKzgProofBatch.ARMPacketSource
import Proofs.BlsG1Neg.ARM64CopyTrace
import Proofs.BlsSkToPk.ARMBlock

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6500000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Packing

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Crypto.BlsG1Neg.ARM64
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Blocks (Context Installed Path)

def pairs (power : Bool) : Nat := if power then 18 else 9
def start (power : Bool) : Nat := if power then 1604 else 1512

theorem copy_linked (power : Bool) :
    checkStraightLine (Calls.program .verify) (start power) (pairCode (pairs power)) = true := by
  cases power <;> decide +kernel

theorem copy_saved (n : Nat) (s : State) :
    Arrays.Keep s (copiedPairs n s) ∧ (copiedPairs n s).readReg64 .x28 = s.readReg64 .x28 := by
  induction n generalizing s with
  | zero => exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  | succ n ih =>
    obtain ⟨h,k⟩ := ih (copyPairState s)
    exact ⟨Arrays.Keep.trans (t := copyPairState s)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ h,k⟩

def events (power : Bool) (s : State) :=
  pairEventsSeries (pairs power) s.pc s.sp (s.readReg64 .x11) (s.readReg64 .x12)

structure Transfer (c : Context) (power : Bool) (s : State) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (start power)
  live : s.status = .Running
  installed : Installed c s
  grants : WordGrants s.mem (s.readReg64 .x11) (s.readReg64 .x12) (2 * pairs power)
  src : (copyRegion (s.readReg64 .x11) (pairs power)).Valid
  dst : (copyRegion (s.readReg64 .x12) (pairs power)).Valid
  sep : (copyRegion (s.readReg64 .x11) (pairs power)).Disjoint
    (copyRegion (s.readReg64 .x12) (pairs power))

variable {c : Context} {power : Bool} {s t : State}

theorem Transfer.run (h : Transfer c power s) :
    Path c s (events power s) (copiedPairs (pairs power) s) := by
  have live := (Crypto.BlsSkToPk.ARM64.block_frame (pairs power) s).2.1.trans h.live
  rw [← copy_pairs _ s h.grants] at live
  have path := Placed.sequence (instructions := pairCode (pairs power)) (start := start power)
    (copy_linked power) h.pc h.installed live
  rw [copy_pairs _ s h.grants,series_events _ _ h.grants] at path
  exact path

theorem Transfer.result (h : Transfer c power s) :
    let t := copiedPairs (pairs power) s
    t.mem = copyWords s.mem (s.readReg64 .x12) (s.readReg64 .x11) (2 * pairs power) ∧
    t.pc = c.base + (if power then 1748#64 else 1584#64) ∧
    Arrays.Keep s t ∧ t.readReg64 .x28 = s.readReg64 .x28 := by
  refine ⟨copy_pairs_memory _ _ h.src h.dst h.sep,?_,copy_saved _ _⟩
  rw [(Crypto.BlsSkToPk.ARM64.block_frame (pairs power) s).2.2.1,h.pc,BitVec.add_assoc]
  cases power <;> rfl

theorem Transfer.paired (h : Transfer c power s) (g : Transfer c power t)
    (sp : s.sp = t.sp) (src : s.readReg64 .x11 = t.readReg64 .x11)
    (dst : s.readReg64 .x12 = t.readReg64 .x12) :
    events power s = events power t ∧ (events power s).length = 2*pairs power := by
  refine ⟨by rw [events,events,h.pc,g.pc,sp,src,dst],?_⟩
  cases power <;> rfl

#print axioms copy_linked
#print axioms copy_saved
#print axioms Transfer.run
#print axioms Transfer.result
#print axioms Transfer.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Packing
