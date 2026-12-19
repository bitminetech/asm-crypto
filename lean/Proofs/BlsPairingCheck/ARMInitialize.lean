import Proofs.BlsPairingCheck.ARMSeedTrace

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Arm64.State}
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Arm64 (Instr)
open Crypto.ARM64.Imported (instructionObservation dataAccesses addWithCarry64_sub)
open Arm64

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {xs : List Pair} {answer : Bool}
open Crypto.BlsPairingCheck.Image
open Crypto.BlsMillerLoop.ARM64 (SeedBlock)
open Crypto.BlsFp12CyclotomicPow.ARM64 (initializeOne)
open Crypto.BlsMillerLoop (CopyAccess)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.BlsG1Neg.ARM64 (pairEventsSeries)
open Crypto.BlsFp12CyclotomicPow.ARM64 (writeZeroEvents)
open Crypto.BlsMillerLoop.ARM64 (paired_copy paired_zero pair_events clear_events)
open Crypto.BlsFp12Conjugate (copied_outside)

attribute [local irreducible] limbStage clearStage

theorem Cursor.seed (c : Cursor start l 52 0 l.count 0 s) (d : OneData start l) :
    Motion start l s (oneEvents s) (oneStage s) ∧ LimbProgress s ∧
    Cursor start l 224 0 l.count 0 (oneStage s) ∧ values (memory (oneStage s)) l.work = oneValue := by
  obtain ⟨pool,a⟩ := c.one_access d
  have e := c.active
  have v := e.access.frame
  have dest : seedDest s = l.work := c.ptrs.work
  have rights := a.first
  rw [← dest] at rights
  obtain ⟨front,h⟩ := limb_path e.live (e.placed .wrapper) c.pc rights
  have next : (limbStage s).pc = start.pc + BitVec.ofNat 64 88 := by
    rw [h.pc,c.pc,BitVec.add_assoc]
    rfl
  have dst : seedDest (limbStage s) = l.work := (c.ptrs.carry h.kept).work
  have valid := a.tail
  rw [← dst] at valid
  have mem : memory (limbStage s) = copyWords (memory s) l.work (oneBase start.pc) 6 := by
    rw [← dest]
    exact h.mem
  obtain ⟨back,g⟩ := clear_path (h.live.trans e.live) (front.keeps_code (e.placed .wrapper)) next valid
    (by rw [dst];exact fun p hit => keep_write front p 1 (a.clear p hit))
  have effect := h.thenBlock g
  have run : Path start.pc s (oneEvents s) (oneStage s) := front.append back
  have out : memory (oneStage s) = initializeOne (memory s) l.work (oneBase start.pc) := by
    rw [initializeOne,← mem,← dst]
    exact g.mem
  obtain ⟨imp,val⟩ := pool.seed v e.fits out
  have fixed : Preserved s (oneStage s) :=
    ⟨effect.stack,effect.live,effect.kept.x18,effect.kept.vregs,effect.kept.fpsr,effect.kept.tpidrEl0⟩
  have step : Motion start l s (oneEvents s) (oneStage s) :=
    ⟨run,e.advance run fixed imp.keeps,fixed,imp⟩
  refine ⟨step,⟨_,h⟩,c.advance step ?_ (c.ptrs.carry effect.kept),val⟩
  rw [oneStage,effect.pc,c.pc,BitVec.add_assoc]
  rfl

#print axioms Cursor.seed

end Crypto.BlsPairingCheck.ARM64
