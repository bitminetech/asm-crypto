import Proofs.KzgBatchInverse.RISCVComposite
import Proofs.KzgBatchInverse.RISCVMul

namespace Crypto.Kzg.BatchInverse.RISCV64.Multiply
open Crypto.Kzg.FrMul.RISCV64
open Crypto.Kzg.FrMul (riscvInstructions)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (CodeGrants Replay execute fragment_replay PublicFlow)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Loaded)
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

theorem native {base : Addr} (c : Invocation base) :
    ∃ events, Replay riscvInstructions base c.cpu program events (execute program c.cpu) := by
  have runnable : c.cpu.mem.canExec base (byteLength riscvInstructions) = true := by
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro j found
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp c.executable j (by
      change j < byteLength riscvInstructions + 2
      omega)
  have entry : CodeGrants riscvInstructions base c.cpu := ⟨c.codeAlign, runnable⟩
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  exact fragment_replay image_checked pc c.code entry (call_grants c.cpu c.data)

theorem paired {base : Addr} (c d : Invocation (receiver base .forward))
    (codeC : Loaded (images base) c.cpu.mem) (codeD : Loaded (images base) d.cpu.mem)
    (same : PublicFlow initialRegisters c.cpu d.cpu) :
    ∃ es : List (List Access), es.length = program.length ∧
      Crypto.RISCV64.Linked.Replay (images base) c.cpu es (execute program c.cpu) ∧
      Crypto.RISCV64.Linked.Replay (images base) d.cpu es (execute program d.cpu) := by
  obtain ⟨es,left⟩ := native c
  obtain ⟨fs,right⟩ := native d
  have e := left.observations_eq.trans ((public_trace same).trans right.observations_eq.symm)
  subst fs
  exact ⟨_,left.event_count,embed_multiply codeC left,embed_multiply codeD right⟩

end Crypto.Kzg.BatchInverse.RISCV64.Multiply
