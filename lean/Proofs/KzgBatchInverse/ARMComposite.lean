import Proofs.KzgBatchInverse.ARMMul
import Proofs.KzgBatchInverse.ARMInversePair
import Proofs.KzgBatchInverse.ARMLinked

namespace Crypto.Kzg.BatchInverse.ARM64.Multiply
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted)
open Crypto.Kzg.FrMul.ARM64
open Crypto.AES128CTR.ARM64 (PublicRegisters)
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem native {base : Address} (c : Invocation base) :
    ∃ events, Replay (Crypto.Kzg.FrMul.ARM64.program base) c.cpu code events (execute c.cpu) := by
  have entry : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨_, _, _, _, status, _⟩ := serial_effect c.cpu (operands c)
  exact fragment_replay verified_code.2 entry c.codeLoaded (status.trans c.live)

theorem embed {base : Address} {s t : Arm64.State} {es : List InstructionObservation}
    (path : Replay (Crypto.Kzg.FrMul.ARM64.program (mulBase base)) s code es t) :
    LinkedExecution (imageAt base) s es t := by
  rw [← mul_base] at path
  exact replay_linked (imageAt := imageAt base) (routine := .callee (.child .product)) path
    (checkStraightLine_permitted verified_code.2)

theorem paired {base : Address} (a b : Invocation (mulBase base))
    (stack : a.cpu.sp = b.cpu.sp)
    (left : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0)
    (right : a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1)
    (dst : a.cpu.readReg64 .x2 = b.cpu.readReg64 .x2)
    (lr : a.cpu.readReg64 .x30 = b.cpu.readReg64 .x30) :
    ∃ es : List InstructionObservation, es.length = 219 ∧ LinkedExecution (imageAt base) a.cpu es (execute a.cpu) ∧
      LinkedExecution (imageAt base) b.cpu es (execute b.cpu) := by
  have same : PublicRegisters (publicArgs false) a.cpu b.cpu := by
    refine ⟨a.pc.trans b.pc.symm,stack,?_⟩
    intro r hit
    change r ∈ [0#5,1#5,2#5,30#5] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl
    · exact left
    · exact right
    · exact dst
    · exact lr
  obtain ⟨es,pa⟩ := native a
  obtain ⟨other,pb⟩ := native b
  obtain rfl := public_trace pa pb same
  exact ⟨_,pa.event_count.trans verified_code.1,embed pa,embed pb⟩

end Crypto.Kzg.BatchInverse.ARM64.Multiply
