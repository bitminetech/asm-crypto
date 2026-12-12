import Proofs.Ed25519PublicKey.ARM64QualifiedPoints

namespace Crypto.Ed25519.PublicKey.ARM64.Qualified

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp2SignBit.ARM64.StandardCall (stationary)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister)
open PointEncode.ARM64 (Invocation SamePublic NativePath borrow saveRegion powerEntry powerEntry_arguments
  callerPrefixPaired powerNativePaired multiplyPaired freezePaired storePaired returnPaired
  returnRegisters ownership_append)

private theorem composeCells {f : Word → Prop} {a b c : Arm64.Memory} (ab : SameCellsOn f a b)
    (bc : SameCellsOn f b c) : SameCellsOn f a c := fun p h => (ab p h).trans (bc p h)

structure EncodeReturn {base : Word} (c : Invocation base) (out : State) : Prop where
  pc : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  stack : out.sp = c.cpu.sp
  status : out.readReg64 .x0 = 0#64
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem encodeSerialPaired {base : Word} {c d : Invocation base} (sameInputs : SamePublic c d) :
    ∃ outC outD seen, NativePath base (stationary (borrow base c.cpu)) 0 c.cpu seen outC ∧
      NativePath base (stationary (borrow base d.cpu)) 0 d.cpu seen outD ∧
      EncodeReturn c outC ∧ EncodeReturn d outD ∧
      (∀ e ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent e)) ∧
      (∀ e ∈ seen, CallAccess (borrow base d.cpu) (observedAccessEvent e)) := by
  obtain ⟨setup, aC, aD, saC, saD⟩ := callerPrefixPaired sameInputs 0
  obtain ⟨_, _, inverse, bC, bD, preMxC, preMxD, sbC, sbD, pbC, pbD⟩ :=
    powerNativePaired sameInputs (0 + setup.length)
  let throughPower := setup ++ inverse
  obtain ⟨_, _, mx, ccC, ccD, preMyC, preMyD, pcC, pcD, scC, scD⟩ :=
    multiplyPaired sameInputs true preMxC preMxD (0 + throughPower.length)
  let throughMx := throughPower ++ mx
  obtain ⟨_, _, my, dC, dD, preFxC, preFxD, pdC, pdD, sdC, sdD⟩ :=
    multiplyPaired sameInputs false preMyC preMyD (0 + throughMx.length)
  let throughMy := throughMx ++ my
  obtain ⟨_, _, fx, eC, eD, preFyC, preFyD, zeroFxC, zeroFxD, peC, peD, seC, seD⟩ :=
    freezePaired sameInputs true preFxC preFxD (0 + throughMy.length)
  let throughFx := throughMy ++ fx
  obtain ⟨_, _, fy, fC, fD, preStoreC, preStoreD, zeroC, zeroD, pfC, pfD, sfC, sfD⟩ :=
    freezePaired sameInputs false preFyC preFyD (0 + throughFx.length)
  let throughFy := throughFx ++ fy
  have cp (q : Invocation base) : SameCellsOn (saveRegion q.cpu).Contains (powerEntry q.cpu).mem
      (frameMem q.cpu 96#64) :=
    fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) (powerEntry_arguments q).memory
  have savedC := composeCells pfC (composeCells peC (composeCells pdC (composeCells pcC (composeCells pbC (cp c)))))
  have savedD := composeCells pfD (composeCells peD (composeCells pdD (composeCells pcD (composeCells pbD (cp d)))))
  obtain ⟨stored, gC, gD, sgC, sgD⟩ := storePaired sameInputs preStoreC preStoreD (0 + throughFy.length)
  let throughStore := throughFy ++ stored
  obtain ⟨_, hC, hD, shC, shD⟩ :=
    returnPaired sameInputs preStoreC preStoreD savedC savedD (0 + throughStore.length)
  have pathC := ((((((aC.append bC).append ccC).append dC).append eC).append fC).append gC).append hC
  have pathD := ((((((aD.append bD).append ccD).append dD).append eD).append fD).append gD).append hD
  have ownedC := ownership_append (ownership_append (ownership_append (ownership_append
    (ownership_append (ownership_append (ownership_append saC sbC) scC) sdC) seC) sfC) sgC) shC
  have ownedD := ownership_append (ownership_append (ownership_append (ownership_append
    (ownership_append (ownership_append (ownership_append saD sbD) scD) sdD) seD) sfD) sgD) shD
  have ec := returnRegisters preStoreC savedC zeroC
  have ed := returnRegisters preStoreD savedD zeroD
  exact ⟨_, _, _, pathC, pathD, ⟨ec.1, ec.2.1, ec.2.2.1, ec.2.2.2.1, ec.2.2.2.2.2⟩,
    ⟨ed.1, ed.2.1, ed.2.2.1, ed.2.2.2.1, ed.2.2.2.2.2⟩, ownedC, ownedD⟩

private theorem EncodeReturn.transport {base : Word} {c : Invocation base} {out actual : State}
    (ret : EncodeReturn c out) (cpu : CPUProjection out = CPUProjection actual) :
    EncodeReturn c actual := by
  have regs (r : Reg) : actual.readReg64 r = out.readReg64 r := by
    rw [← projection_read64 actual, ← cpu, projection_read64]
  exact ⟨(congrArg State.pc cpu).symm.trans ret.pc,
    (congrArg State.status cpu).symm.trans ret.live, (congrArg State.sp cpu).symm.trans ret.stack,
    (regs _).trans ret.status, fun i => (regs _).trans (ret.saved i)⟩

theorem encodePaired {base : Word} {c d : Invocation base} (sameInputs : SamePublic c d)
    (envC : BorrowEnvironment (borrow base c.cpu) (fun _ => True))
    (envD : BorrowEnvironment (borrow base d.cpu) (fun _ => True)) :
    ∃ outC outD seen, NativePath base envC 0 c.cpu seen outC ∧ NativePath base envD 0 d.cpu seen outD ∧
      EncodeReturn c outC ∧ EncodeReturn d outD ∧
      (∀ e ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent e)) ∧
      ∀ e ∈ seen, CallAccess (borrow base d.cpu) (observedAccessEvent e) := by
  obtain ⟨_, _, seen, serialC, serialD, returnC, returnD, ownC, ownD⟩ := encodeSerialPaired sameInputs
  obtain ⟨outC, runC, cpuC, _⟩ := serialC.rebase returnC.live ownC envC c.cpu rfl (fun _ _ => rfl)
  obtain ⟨outD, runD, cpuD, _⟩ := serialD.rebase returnD.live ownD envD d.cpu rfl (fun _ _ => rfl)
  exact ⟨outC, outD, seen, runC, runD, returnC.transport cpuC, returnD.transport cpuD, ownC, ownD⟩

end Crypto.Ed25519.PublicKey.ARM64.Qualified
