import Proofs.BlsPairingCheck.X86SeedTrace

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : X86.Cpu} {rights : Authority}
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations Grants)
open Crypto.KzgBitReversal.X86_64 (immediate)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.Poly1305.X86_64 (saveWord)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {xs : List Pair} {answer : Bool}
open Crypto.BlsPairingCheck.Image
open Crypto.BlsMillerLoop.X86_64 (SeedBlock)
open Crypto.BlsFp12CyclotomicPow.ARM64 (initializeOne)
open Crypto.BlsMillerLoop (CopyAccess)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord)
open Crypto.BlsMillerLoop.X86_64 (relative_one)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsMillerLoop.X86_64 (limb_grants clear_grants zero_fill limb_copy)
open Crypto.BlsFp12Conjugate (copied_outside)

attribute [local irreducible] limbStage clearStage

theorem Cursor.seed (c : Cursor start auth l 33 0 l.count 0 s) (d : OneData start auth l) :
    Motion start auth l s (oneEvents s) (oneStage s) ∧ LimbProgress s ∧
    Cursor start auth l 558 0 l.count 0 (oneStage s) ∧ values (memory (oneStage s)) l.work = oneValue := by
  obtain ⟨pool,a⟩ := c.one_access d
  have e := c.active
  have v := e.access.frame
  have dest : seedDest s = l.work := c.ptrs.work
  have rights := a.first
  rw [← dest] at rights
  obtain ⟨front,h⟩ := limb_path e.live e.placed c.pc rights
  have next : (limbStage s).rip = start.rip + BitVec.ofNat 64 90 := by
    rw [h.pc,c.pc,BitVec.add_assoc]
    rfl
  have dst : seedDest (limbStage s) = l.work := (c.ptrs.carry h.kept).work
  have valid := a.tail
  rw [← dst] at valid
  have mem : memory (limbStage s) = copyWords (memory s) l.work (oneBase start.rip) 6 := by
    rw [← dest]
    exact h.mem
  obtain ⟨back,g⟩ := clear_path h.live (LinkedReplay.placed front e.placed) next valid
    (by rw [dst];exact a.clear)
  have effect := h.thenBlock g
  have run : Path start auth s (oneEvents s) (oneStage s) := .wrapper (front.append back)
  have out : memory (oneStage s) = initializeOne (memory s) l.work (oneBase start.rip) := by
    rw [initializeOne,← mem,← dst]
    exact g.mem
  obtain ⟨imp,val⟩ := pool.seed v e.fits out
  have fixed : Preserved s (oneStage s) :=
    ⟨effect.stack,effect.live.trans e.live.symm⟩
  have step : Motion start auth l s (oneEvents s) (oneStage s) :=
    ⟨run,e.advance run fixed imp.keeps,fixed,imp⟩
  refine ⟨step,⟨_,h⟩,c.advance step ?_ (c.ptrs.carry effect.kept),val⟩
  rw [oneStage,effect.pc,c.pc,BitVec.add_assoc]
  rfl

#print axioms Cursor.seed

end Crypto.BlsPairingCheck.X86_64
