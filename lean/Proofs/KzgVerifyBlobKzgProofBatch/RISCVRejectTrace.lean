import Proofs.KzgVerifyBlobKzgProofBatch.RISCVReject

set_option autoImplicit false
set_option maxRecDepth 45000
set_option maxHeartbeats 8000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject

open Crypto.RISCV64 (CPU Access Instruction reg_put reg_advance pc_advance)
open Crypto.Poly1305.RISCV64 (execute callerLeave scalar)
open Crypto.HMACSHA256.RISCV64 (frameSlots FrameSlot)
open Crypto.Kzg.BatchImages.RISCV64 (leave locals)
open Crypto.AES128CTR.RISCV64 (Op observations observations_append runDecoded)
open Crypto.BlsXmd.RISCV64 (li ins lift)

theorem return_events (s t : CPU) (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations ((leave .blob).map lower) s = observations ((leave .blob).map lower) t := by
  simp (config := {decide := true}) [leave,locals,callerLeave,frameSlots,observations,lower,scalar,
    Op.accesses,Op.step,Crypto.Poly1305.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses,Instruction.step,pc,sp,reg_put,pc_advance,reg_advance]

theorem same_trace (k : Check) (s t : CPU) (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5)
    (rs : s.reg 10 = k.raw) (rt : t.reg 10 = k.raw) :
    log k s = log k t := by
  let a := execute (test k) s
  let b := execute (test k) t
  have here : a.pc = b.pc := by simp only [a,b,gate,pc,rs,rt]
  have stack : a.reg 2#5 = b.reg 2#5 := by unfold a b; rw [gate,gate]; exact sp
  have rep : observations ((report k).map lower) a = observations ((report k).map lower) b := by
    cases k
    case parse => rfl
    all_goals exact congrArg (fun x => [[Access.fetch x 2]]) here
  have next : (runDecoded ((report k).map lower) a).pc = (runDecoded ((report k).map lower) b).pc := by
    cases k
    case parse => exact here
    all_goals exact congrArg (· + 2#64) here
  have eq : (runDecoded ((report k).map lower) a).reg 2#5 =
      (runDecoded ((report k).map lower) b).reg 2#5 := by
    have hs := reported k a (by unfold a; rw [gate]; exact rs)
    have ht := reported k b (by unfold b; rw [gate]; exact rt)
    have e := hs.2.2.trans (stack.trans ht.2.2.symm)
    cases k <;> exact e
  unfold log exitOps
  rw [gate_log,gate_log,pc,List.map_append,observations_append,observations_append,
    rep,return_events _ _ next eq]

#print axioms return_events
#print axioms same_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject
