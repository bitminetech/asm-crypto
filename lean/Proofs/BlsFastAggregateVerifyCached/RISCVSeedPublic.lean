import Proofs.BlsFastAggregateVerifyCached.RISCVSeedPath

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64

open Crypto.BlsFastAggregateVerifyCached.Image
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.AES128CTR.RISCV64 (Op observations public_fragment public_final_fetch)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsCoreVerifyPoint.RISCV64 (cycleEvents block_public scalar)

theorem zero_public {s t : CPU} (pc : s.pc = t.pc)
    (dst : s.reg 30#5 = t.reg 30#5) (a : s.reg 7#5 = 6#64) (b : t.reg 7#5 = 6#64)
    (n : Nat) (bound : n ≤ 6) : zeroEvents s n = zeroEvents t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [zeroEvents,zeroEvents,ih (by omega)]
    have x := clear_effect s a n (by omega)
    have y := clear_effect t b n (by omega)
    have same : PublicFlow [30#5] (zeroPrefix s n) (zeroPrefix t n) := by
      refine ⟨by rw [x.pc,y.pc,pc],?_⟩
      intro r hr
      obtain rfl := List.mem_singleton.mp hr
      have eq : (zeroPrefix s n).reg 30 = (zeroPrefix t n).reg 30 := by
        rw [x.target,y.target]
        exact congrArg (· + BitVec.ofNat 64 (8 * n)) dst
      exact eq
    exact congrArg (List.append (zeroEvents t n)) (public_final_fetch
      (ops := zeroRound.take 3) (last := scalar (.branch .ne 7 0 (-8)) 4)
      (by decide +kernel) same (by intro; rfl))

theorem initX_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    initXTrace s = initXTrace t := by
  have same : PublicFlow [] s t := ⟨pc,by simp⟩
  have eq := (public_fragment (ops := startX) (selected := []) (by decide +kernel) same).1
  rw [initXTrace,initXTrace,eq]
  apply congrArg (List.append _)
  obtain ⟨x,sx⟩ := startX_effect s
  obtain ⟨y,sy⟩ := startX_effect t
  exact block_public .one _ _ x.count y.count (by rw [x.pc,y.pc,pc])
    (by rw [sx,sy,pc]) (by rw [x.ptr,y.ptr,sp]) 6 le_rfl

theorem initY_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    initYTrace s = initYTrace t := by
  have same : PublicFlow [] s t := ⟨pc,by simp⟩
  have eq := (public_fragment (ops := startY) (selected := []) (by decide +kernel) same).1
  rw [initYTrace,initYTrace,eq]
  apply congrArg (List.append _)
  obtain ⟨x,sx⟩ := startY_effect s
  obtain ⟨y,sy⟩ := startY_effect t
  exact block_public .one _ _ x.count y.count (by rw [x.pc,y.pc,pc])
    (by rw [sx,sy,pc]) (by rw [x.ptr,y.ptr,sp]) 6 le_rfl

theorem initZ_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    initZTrace s = initZTrace t := by
  have same : PublicFlow [] s t := ⟨pc,by simp⟩
  have eq := (public_fragment (ops := startZ) (selected := []) (by decide +kernel) same).1
  rw [initZTrace,initZTrace,eq]
  apply congrArg (List.append _)
  have x := startZ_effect s
  have y := startZ_effect t
  exact zero_public (by rw [x.pc,y.pc,pc]) (by rw [x.ptr,y.ptr,sp]) x.count y.count 6 le_rfl

#print axioms zero_public
#print axioms initX_public
#print axioms initY_public
#print axioms initZ_public

end Crypto.BlsFastAggregateVerifyCached.RISCV64
