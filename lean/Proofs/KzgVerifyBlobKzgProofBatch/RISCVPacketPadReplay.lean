import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketPad
import Proofs.KzgVerifyImpl.RISCVPadReplay

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPad

open Crypto.Kzg.VerifyImpl.RISCV64 (zeroCycle)
open Crypto.RISCV64 (CPU Addr Access reg_zero)
open Crypto.AES128CTR.RISCV64 (DataGrants public_fragment observations observations_length)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsG1Uncompress.RISCV64 (zeroLoop zero_prefix zero_cycle_data zeroEvents zero_cycle_flow)

open Crypto.Kzg.VerifyImpl.RISCV64 (pad_public)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Records (Context)
open PointArgs (Path)

theorem stageCode {ctx : Context} (profile : ctx.profile ∈ riscvShaCalls) :
    Placed.checkFragment ctx.profile 1202 zeroStart = true ∧
    Placed.checkFragment ctx.profile 1208 zeroCycle = true :=
  Bool.and_eq_true _ _ |>.mp (pad_checked profile)

theorem pad_loop {ctx : Context} (profile : ctx.profile ∈ riscvShaCalls) (s : CPU)
    (pc : s.pc = ctx.base + 1208#64)
    (image : Placed.Installed ctx.profile ctx.base s) (entry : CodeGrants (Calls.bytes ctx.profile) ctx.base s)
    (cnt : s.reg 7#5 = 6#64)
    (write : ∀ i < 6, (Access.write (s.reg 30#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true)
    (n : Nat) (bound : n ≤ 6) : Path ctx.profile ctx.base s (zeroEvents s n) (zeroLoop s n) := by
  induction n with
  | zero => exact .nil s
  | succ n ih =>
    have path := ih (by omega)
    obtain ⟨ready,code⟩ := Placed.keeps_code path image entry
    have h := zero_prefix s cnt n (by omega)
    have here : (zeroLoop s n).pc = ctx.base + 1208#64 := by
      rw [h.2.2.2,if_neg (by omega : n ≠ 6),pc]
    have data := zero_cycle_data (zeroLoop s n) (by rw [h.2.1];exact Transport.permitted (ctx := ctx) path _ (write n bound))
    exact path.append (Placed.fragment_replay (stageCode (ctx := ctx) profile).2 here ready code data)

def padTrace (s : CPU) :=
  observations (zeroStart) s ++ zeroEvents (execute (zeroStart) s) 6

theorem pad_linked {ctx : Context} (profile : ctx.profile ∈ riscvShaCalls) (s : CPU)
    (pc : s.pc = ctx.base + 1202#64)
    (image : Placed.Installed ctx.profile ctx.base s) (entry : CodeGrants (Calls.bytes ctx.profile) ctx.base s)
    (write : ∀ i < 6, (Access.write (s.reg 24#5 + 824#64 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true) :
    Path ctx.profile ctx.base s (padTrace s) (padOut s) := by
  have g : DataGrants (zeroStart) s := by
    apply DataGrants.no_memory
    decide +kernel
  have init := Placed.fragment_replay (stageCode (ctx := ctx) profile).1 pc image entry g
  obtain ⟨i,e⟩ := Placed.keeps_code init image entry
  obtain ⟨ptr,cnt,m,next⟩ := zero_start s
  refine init.append (pad_loop (ctx := ctx) profile (execute (zeroStart) s) ?_ i e cnt ?_ 6 le_rfl)
  · rw [next,pc,BitVec.add_assoc];rfl
  · rw [ptr,m]; exact write

theorem pad_same (s t : CPU) (pc : s.pc = t.pc) (dst : s.reg 24#5 = t.reg 24#5) :
    padTrace s = padTrace t ∧ (padTrace s).length = 26 := by
  have flow := public_fragment (ops := zeroStart) (selected := [])
    (by decide +kernel) (show PublicFlow [] s t from ⟨pc, by simp⟩)
  obtain ⟨a,b,_,c⟩ := zero_start s
  obtain ⟨d,e,_,f⟩ := zero_start t
  have x := pad_public (execute (zeroStart) s) (execute (zeroStart) t)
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


#print axioms stageCode
#print axioms pad_loop
#print axioms pad_linked
#print axioms pad_same

end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPad
