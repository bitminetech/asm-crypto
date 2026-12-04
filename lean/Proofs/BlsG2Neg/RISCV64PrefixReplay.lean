import Proofs.BlsG2Neg.RISCV64Prepared
import Proofs.BlsG2Neg.RISCV64WrapperReplay

namespace Crypto.BlsG2Neg.RISCV64

open Crypto.BlsG1Neg.RISCV64 (copyIterations)
open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64 (CodeGrants DataGrants Op Replay execute fragment_replay loaded)
open Crypto.X25519.Add.RISCV64 (execute_append)

structure PrefixGrants (s : CPU) : Prop where
  enter : DataGrants entry s
  setupX : DataGrants (setupCode .x) (entered s)
  copyX : DataGrants (copyIterations 12) (copyStart .x (entered s))
  setupZ : DataGrants (setupCode .z) (firstCopy s)
  copyZ : DataGrants (copyIterations 12) (copyStart .z (firstCopy s))
  arguments : DataGrants arguments (secondCopy s)

private theorem loop_counter (site : Site) (s : CPU) :
    (copyStart site s).reg 7#5 = 12#64 := by
  simp (config := {decide := true}) [copyStart, CPU.reg, CPU.put]

set_option maxRecDepth 8192 in
theorem prefix_replay {base : Addr} (s : CPU)
    (pc : s.pc = base) (image : loaded riscvInstructions base s)
    (code : CodeGrants riscvInstructions base s) (data : PrefixGrants s) :
    ∃ events, Replay riscvInstructions base s wrapperPrefix events (prepared s) := by
  have entryPC : s.pc = base + BitVec.ofNat 64 0 := by simpa using pc
  obtain ⟨a, enter⟩ := fragment_replay entry_checked entryPC image code data.enter
  rw [entered_effect] at enter
  obtain ⟨atEntry, entryGrant⟩ := enter.keeps_code image code
  have setupXPC : (entered s).pc = base + BitVec.ofNat 64 32 := by
    change s.pc + 32#64 = _
    rw [pc]
  obtain ⟨b, setupX⟩ := fragment_replay x_setup_checked setupXPC atEntry entryGrant data.setupX
  rw [show execute (copyX.take 3) (entered s) = copyStart .x (entered s) from copy_setup .x _] at setupX
  obtain ⟨xImage, xGrant⟩ := setupX.keeps_code atEntry entryGrant
  have xPC : (copyStart .x (entered s)).pc = base + BitVec.ofNat 64 Site.x.loopOffset := by
    change (entered s).pc + 6#64 = _
    rw [setupXPC, BitVec.add_assoc]
    rfl
  obtain ⟨c, copyX⟩ := copy_replay .x 12 _ (loop_counter .x _) (by decide) xPC xImage xGrant data.copyX
  obtain ⟨afterX, afterXGrant⟩ := copyX.keeps_code xImage xGrant
  have setupZPC : (firstCopy s).pc = base + BitVec.ofNat 64 56 := by
    change (copyRun .x (entered s)).pc = _
    rw [(copy_outcome .x _).1, setupXPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  obtain ⟨d, setupZ⟩ := fragment_replay z_setup_checked setupZPC afterX afterXGrant data.setupZ
  rw [show execute (copyZ.take 3) (firstCopy s) = copyStart .z (firstCopy s) from copy_setup .z _] at setupZ
  obtain ⟨zImage, zGrant⟩ := setupZ.keeps_code afterX afterXGrant
  have zPC : (copyStart .z (firstCopy s)).pc = base + BitVec.ofNat 64 Site.z.loopOffset := by
    change (firstCopy s).pc + 10#64 = _
    rw [setupZPC, BitVec.add_assoc]
    rfl
  obtain ⟨e, copyZ⟩ := copy_replay .z 12 _ (loop_counter .z _) (by decide) zPC zImage zGrant data.copyZ
  obtain ⟨afterZ, afterZGrant⟩ := copyZ.keeps_code zImage zGrant
  have argumentsPC : (secondCopy s).pc = base + BitVec.ofNat 64 84 := by
    change (copyRun .z (firstCopy s)).pc = _
    rw [(copy_outcome .z _).1, setupZPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  obtain ⟨f, placed⟩ := fragment_replay arguments_checked argumentsPC afterZ afterZGrant data.arguments
  rw [arguments_effect] at placed
  exact ⟨a ++ b ++ c ++ d ++ e ++ f, ((((enter.append setupX).append copyX).append setupZ).append copyZ).append placed⟩

end Crypto.BlsG2Neg.RISCV64
