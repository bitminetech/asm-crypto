import Proofs.KzgVerifyImpl.RISCVPad
import Proofs.KzgVerifyImpl.RISCVCopyReplay

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.RISCV64

open Crypto.KzgVerifyImpl.Image
open Crypto.RISCV64 (CPU Addr Access reg_zero)
open Crypto.AES128CTR.RISCV64 (DataGrants public_fragment observations observations_length)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsG1Uncompress.RISCV64 (zeroLoop zero_prefix zero_cycle_data zeroEvents zero_cycle_flow)

theorem pad_loop {base : Addr} (second : Bool) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (padPC second + 6))
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s)
    (cnt : s.reg 7#5 = 6#64)
    (write : ∀ i < 6, (Access.write (s.reg 30#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true)
    (n : Nat) (bound : n ≤ 6) : Replay base s (zeroEvents s n) (zeroLoop s n) := by
  induction n with
  | zero => exact .nil s
  | succ n ih =>
    have path := ih (by omega)
    obtain ⟨ready,code⟩ := path.keeps_code image entry
    have h := zero_prefix s cnt n (by omega)
    have here : (zeroLoop s n).pc = base + BitVec.ofNat 64 (padPC second + 6) := by
      rw [h.2.2.2,if_neg (by omega : n ≠ 6),pc]
    have data := zero_cycle_data (zeroLoop s n) (by rw [h.2.1];exact path.granted _ (write n bound))
    exact path.append (fragment_replay (pad_checked second).2 here ready code data)

theorem pad_public (s t : CPU) (flow : PublicFlow [0#5,30#5,7#5] s t) (n : Nat) :
    zeroEvents s n = zeroEvents t n ∧ (zeroEvents s n).length = 4*n ∧
    PublicFlow [0#5,30#5,7#5] (zeroLoop s n) (zeroLoop t n) := by
  induction n with
  | zero => exact ⟨rfl,rfl,flow⟩
  | succ n ih =>
    have step := zero_cycle_flow _ _ ih.2.2
    refine ⟨?_,?_,step.2⟩
    · rw [zeroEvents,zeroEvents,ih.1,step.1]
    · rw [zeroEvents,List.length_append,ih.2.1,observations_length,Nat.mul_succ]
      rfl

def padTrace (second : Bool) (s : CPU) :=
  observations (zeroStart second) s ++ zeroEvents (execute (zeroStart second) s) 6

theorem pad_linked {base : Addr} (second : Bool) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (padPC second))
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s)
    (write : ∀ i < 6, (Access.write (s.reg 20#5 + padOffset second + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true) :
    Replay base s (padTrace second s) (padOut second s) := by
  have g : DataGrants (zeroStart second) s := by
    apply DataGrants.no_memory
    cases second <;> decide +kernel
  have init := fragment_replay (pad_checked second).1 pc image entry g
  obtain ⟨i,e⟩ := init.keeps_code image entry
  obtain ⟨ptr,cnt,m,next⟩ := zero_start second s
  refine init.append (pad_loop second (execute (zeroStart second) s) ?_ i e cnt ?_ 6 le_rfl)
  · rw [next,pc,BitVec.add_assoc,BitVec.ofNat_add]
  · rw [ptr,m]; exact write

theorem pad_same (second : Bool) (s t : CPU) (pc : s.pc = t.pc) (dst : s.reg 20#5 = t.reg 20#5) :
    padTrace second s = padTrace second t ∧ (padTrace second s).length = 26 := by
  have flow := public_fragment (ops := zeroStart second) (selected := [])
    (by cases second <;> decide +kernel) (show PublicFlow [] s t from ⟨pc, by simp⟩)
  obtain ⟨a,b,_,c⟩ := zero_start second s
  obtain ⟨d,e,_,f⟩ := zero_start second t
  have x := pad_public (execute (zeroStart second) s) (execute (zeroStart second) t)
    (by
      refine ⟨by rw [c,f,pc],?_⟩
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (reg_zero _).trans (reg_zero _).symm
      · rw [a,d,dst]
      · rw [b,e]) 6
  unfold padTrace
  exact ⟨congrArg₂ List.append flow.1 x.1, by rw [List.length_append,observations_length,x.2.1]; rfl⟩

#print axioms pad_loop
#print axioms pad_public
#print axioms pad_linked
#print axioms pad_same

end Crypto.Kzg.VerifyImpl.RISCV64
