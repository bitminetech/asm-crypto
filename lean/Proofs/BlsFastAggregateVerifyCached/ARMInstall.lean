import Proofs.BlsFastAggregateVerifyCached.ARMSetup
import Proofs.BlsAggregateKeys.Memory

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64

open Crypto.BlsAggregateKeys (install)
open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.BlsG1Mul.ARM64 (one_memory one_frame zero_output pool destination oneCode zeroCode)
open Crypto.BlsG1Neg.ARM64 (copyRegion WordGrants)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

structure InitSpace (sp one : BitVec 64) : Prop where
  valid : (copyRegion one 3).Valid
  first : (copyRegion sp 3).Valid
  second : (copyRegion (sp + 48#64) 3).Valid
  x : (copyRegion one 3).Disjoint (copyRegion sp 3)
  y : (copyRegion one 3).Disjoint (copyRegion (sp + 48#64) 3)

theorem initialize_effect (s : State) (base : BitVec 64) (pc : s.pc = base + 96#64)
    (g : InitSpace s.sp (base + 18736#64))
    (rx : WordGrants s.mem (base + 18736#64) s.sp 6)
    (ry : WordGrants s.mem (base + 18736#64) (s.sp+48#64) 6)
    (rz : ∀ i : Fin 6, s.mem.canWrite (s.sp + 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    InitGrants s ∧ (initZ s).mem = install s.mem s.sp (base + 18736#64) := by
  have sx : pool s 18584#64 = base + 18736#64 := by
    rw [pool,pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have dx : destination s 0 = s.sp := by exact BitVec.add_zero _
  have first : WordGrants s.mem (pool s 18584#64) (destination s 0) 6 := by rwa [sx,dx]
  have x := one_frame s 18584#64 0 first
  have xmem : (initX s).mem = copyWords s.mem s.sp (base+18736#64) 6 := by
    have h := one_memory s 18584#64 0 (by rw [sx];exact g.valid) (by rw [dx];exact g.first)
      (by rw [sx,dx];exact g.x) first
    rw [sx,dx] at h;exact h
  have sy : pool (initX s) 18548#64 = base + 18736#64 := by
    rw [pool,initX,x.2.2,pc,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have dy : destination (initX s) 48 = s.sp + 48#64 := by rw [destination,initX,x.1];rfl
  have second : WordGrants (initX s).mem (pool (initX s) 18548#64) (destination (initX s) 48) 6 := by
    rw [sy,dy,xmem]
    intro i hi
    obtain ⟨r,w⟩ := ry i hi
    exact ⟨writeWords_canRead _ _ _ _ _ _ r,by rw [copyWords,writeWords_canWrite];exact w⟩
  have y := one_frame (initX s) 18548#64 48 second
  have ymem : (initY s).mem = copyWords (initX s).mem (s.sp+48#64) (base+18736#64) 6 := by
    have h := one_memory (initX s) 18548#64 48 (by rw [sy];exact g.valid)
      (by rw [dy];exact g.second) (by rw [sy,dy];exact g.y) second
    rw [sy,dy] at h;exact h
  have sp : (initY s).sp = s.sp := y.1.trans x.1
  have zeros : ∀ i : Fin 6, (initY s).mem.canWrite ((initY s).sp + (96#12).zeroExtend 64 +
      BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    intro i
    rw [ymem,xmem,sp]
    unfold copyWords
    rw [writeWords_canWrite,writeWords_canWrite]
    exact rz i
  refine ⟨⟨first,second,zeros⟩,?_⟩
  rw [initZ,(zero_output (initY s) 96 zeros).memory,sp,ymem,xmem]
  rfl

#print axioms initialize_effect

end Crypto.BlsFastAggregateVerifyCached.ARM64
