import Proofs.BlsG1Mul.RISCVStandardLeaveGrants
import Proofs.BlsG1Mul.RISCVStandardReturnStatus

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem leave_phase (entry s : CPU)
    (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt entry) s.mem)
    (executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s)
    (pc : s.pc = entry.pc + 204#64)
    (valid : (savedArea entry).Valid)
    (sp : s.reg 2#5 = entry.reg 2#5 - 544#64)
    (aligned : (entry.reg 1#5).toNat % 2 = 0)
    (saved : ∀ p, (savedArea entry).Contains p →
      s.mem.cells p = (writeWords entry.mem (entry.reg 2#5-112#64)
        (fun i => entry.reg (frameSlot i).register) 13).cells p)
    (reads : ∀ i < 13,
      (Access.read (s.reg 2#5 + BitVec.ofNat 64 (432 + 8 * i)) .double).permitted s.mem = true) :
    Replay (imagesAt entry) s (observations leave s) (execute leave s) ∧
      ReturnFacts entry (execute leave s) ∧ (execute leave s).reg 10#5 = 0#64 ∧
      (execute leave s).mem = s.mem := by
  let t := execute zeroStatus s
  have e := zero_status_effect s
  have tSP : t.reg 2#5 = s.reg 2#5 := e.2.2.2 2#5 (by decide)
  have tMem : t.mem = s.mem := e.2.1
  have tSaved : ∀ p, (savedArea entry).Contains p →
      t.mem.cells p = (writeWords entry.mem (entry.reg 2#5-112#64)
        (fun i => entry.reg (frameSlot i).register) 13).cells p := by
    intro p hit
    rw [tMem]
    exact saved p hit
  have facts := release_facts entry t valid (tSP.trans sp) aligned tSaved
  have status := release_preserves_status t
  have run := leave_replay entry s loaded executable pc (leave_grants s reads)
  have finish : execute leave s = execute release t := by
    rw [leave_shape]
    change execute (zeroStatus ++ release) s = execute release (execute zeroStatus s)
    simp [execute, List.foldl_append]
  refine ⟨run, ?_, ?_, ?_⟩
  · rw [finish]; exact facts.1
  · rw [finish, status]; exact e.1
  · rw [finish, facts.2, tMem]

#print axioms leave_phase
end Crypto.BlsG1Mul.Standard.RISCV64
