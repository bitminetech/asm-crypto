import Proofs.BlsG1Neg.RISCV64ActualWrapperReplay

namespace Crypto.BlsG1Neg.RISCV64Actual
open Crypto.BlsG1Neg.RISCV64 (copyIterations)

open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64 (CodeGrants DataGrants Op Replay execute fragment_replay loaded)
open Crypto.X25519.Add.RISCV64 (execute_append)

structure PrefixGrants (s : CPU) : Prop where
  enter : DataGrants entry s
  setupX : DataGrants (setupCode .x) (entered s)
  copyX : DataGrants (copyIterations 6) (copyStart .x (entered s))
  setupZ : DataGrants (setupCode .z) (firstCopy s)
  copyZ : DataGrants (copyIterations 6) (copyStart .z (firstCopy s))
  setupY : DataGrants (setupCode .y) (secondCopy s)
  copyY : DataGrants (copyIterations 6) (copyStart .y (secondCopy s))
  arguments : DataGrants arguments (staged s)

private theorem loop_counter (site : Site) (s : CPU) :
    (copyStart site s).reg 7#5 = 6#64 := by
  simp (config := {decide := true}) [copyStart, CPU.reg, CPU.put]

set_option maxRecDepth 8192 in
theorem prefix_replay {base : Addr} (s : CPU)
    (pc : s.pc = base) (loadedCode : loaded image base s)
    (code : CodeGrants image base s) (data : PrefixGrants s) :
    ∃ events, Replay image base s wrapperPrefix events (prepared s) := by
  have entryPC : s.pc = base + BitVec.ofNat 64 0 := by simpa using pc
  obtain ⟨a, enter⟩ := fragment_replay entry_checked entryPC loadedCode code data.enter
  rw [entered_effect] at enter
  obtain ⟨atEntry, entryGrant⟩ := enter.keeps_code loadedCode code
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
  obtain ⟨c, copyX⟩ := copy_replay .x 6 _ (loop_counter .x _) (by decide) xPC xImage xGrant data.copyX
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
  obtain ⟨e, copyZ⟩ := copy_replay .z 6 _ (loop_counter .z _) (by decide) zPC zImage zGrant data.copyZ
  obtain ⟨afterZ, afterZGrant⟩ := copyZ.keeps_code zImage zGrant
  have setupYPC : (secondCopy s).pc = base + BitVec.ofNat 64 84 := by
    change (copyRun .z (firstCopy s)).pc = _
    rw [(copy_outcome .z _).1, setupZPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  obtain ⟨f, setupY⟩ := fragment_replay y_setup_checked setupYPC afterZ afterZGrant data.setupY
  rw [show execute (stage.take 3) (secondCopy s) = copyStart .y (secondCopy s) from copy_setup .y _] at setupY
  obtain ⟨yImage, yGrant⟩ := setupY.keeps_code afterZ afterZGrant
  have yPC : (copyStart .y (secondCopy s)).pc = base + BitVec.ofNat 64 Site.y.loopOffset := by
    change (secondCopy s).pc + 8#64 = _
    rw [setupYPC, BitVec.add_assoc]
    rfl
  obtain ⟨g, copyY⟩ := copy_replay .y 6 _ (loop_counter .y _) (by decide) yPC yImage yGrant data.copyY
  obtain ⟨afterY, afterYGrant⟩ := copyY.keeps_code yImage yGrant
  have argumentsPC : (staged s).pc = base + BitVec.ofNat 64 110 := by
    change (copyRun .y (secondCopy s)).pc = _
    rw [(copy_outcome .y _).1, setupYPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  obtain ⟨h, placed⟩ := fragment_replay arguments_checked argumentsPC afterY afterYGrant data.arguments
  rw [arguments_effect] at placed
  exact ⟨a ++ b ++ c ++ d ++ e ++ f ++ g ++ h,
    ((((((enter.append setupX).append copyX).append setupZ).append copyZ).append setupY).append copyY).append placed⟩

end Crypto.BlsG1Neg.RISCV64Actual
