import Proofs.AES128CTR.X86SboxInput
import Proofs.AES128CTR.X86SboxCore

namespace Crypto.AES128CTR.X86_64

open X86

def executeSboxBody (s : Cpu) : Cpu :=
  (List.finRange 8).foldl runAffineLane (executeSboxCore (initializeSbox s))

attribute [local irreducible] initializeSbox executeSboxCore runAffineLane

theorem sbox_body_effect (s : Cpu) (live : s.ms = none) (separate : SboxInputSeparation s)
    (operands : canonicalSpan (s.rip + 110#64) ((sboxOperations.map sboxSpan).sum + 29)) :
    let out := executeSboxBody s
    sourcePlanes out = substitute (sourcePlanes s) ∧ SboxRegisters s out := by
  let start := initializeSbox s
  let core := executeSboxCore start
  obtain ⟨input, saved, initSP, initPtr, ready⟩ := initialize_effect s live separate
  have sites : canonicalSpan start.rip ((sboxOperations.map sboxSpan).sum + 29) := by
    rw [initialize_cursor s live]
    exact operands
  obtain ⟨value, workspace, _⟩ := sbox_core_effect start ready (saved.trans input.symm) sites
  obtain ⟨data, ptr, _, stack, active⟩ := affine_fold_effect core workspace.running (List.finRange 8)
  dsimp only [executeSboxBody]
  refine ⟨?_, ⟨stack.trans (workspace.stack.trans initSP), ptr.trans (workspace.output.trans initPtr), active⟩⟩
  funext i
  unfold sourcePlanes
  rw [ptr, data]
  change (writeLanes core.mem (core.regs.get .rdi) (affine (squareOutputs core)) (List.finRange 8)).readSize .q
    (laneAddress (core.regs.get .rdi) i) = _
  rw [read_lane_written, if_pos (List.mem_finRange i), value, input]
  rfl

end Crypto.AES128CTR.X86_64
