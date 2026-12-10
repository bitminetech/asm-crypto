import Proofs.Ed25519ScalarReduce.ARMReplay
import Proofs.Ed25519ScalarReduce.ARMBlocks

namespace Crypto.Ed25519.ScalarReduce.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame nativeSaved)
open Crypto.Ed25519.PublicKey.ARM64 (linkedBranch linkedBranch_effect)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine_permitted decodeAt fragment_replay)
open Crypto.P256.ModAdd (Words selectLimbs)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)

abbrev MulInputs (s : Arm64.State) :=
  Crypto.P256.ModMul.ARM64.Operands (ScalarMul.ARM64.reordered s)

theorem branch_sp (s : Arm64.State) (delta : Addr) :
    (linkedBranch s delta).sp = s.sp := rfl

theorem branch_gpr (s : Arm64.State) (delta : Addr) (r : BitVec 5) (hne : r ≠ 30#5) :
    (linkedBranch s delta).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  change ((s.writeReg64 .lr (s.pc + 4)).setPC (s.pc + delta)).readReg64 (.gpr r) = _
  simp [Arm64.State.setPC, Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64,
    Arm64.State.writeReg, Arm64.RegFile.read, Arm64.RegFile.write, hne]

set_option maxRecDepth 32768 in
theorem mul_registers (s : Arm64.State) :
    RegisterFrame nativeSaved s (ScalarMul.ARM64.execute s) :=
  decoded_register_frame nativeSaved ScalarMul.ARM64.code s (by decide +kernel)

theorem mul_sp (s : Arm64.State) : (ScalarMul.ARM64.execute s).sp = s.sp :=
  Crypto.Kzg.FrMul.ARM64.checkStack s ScalarMul.ARM64.code (by decide +kernel)

theorem add_registers (s : Arm64.State) :
    RegisterFrame nativeSaved s (Crypto.Ed25519.ScalarAdd.ARM64.execute s) :=
  decoded_register_frame nativeSaved Crypto.Ed25519.ScalarAdd.ARM64.code s (by decide +kernel)

theorem multiply_body {base : Addr} (s : Arm64.State)
    (cursor : s.pc = base + mulDelta)
    (loaded : (Text.program base .multiply).CodeLoaded s.mem)
    (live : s.status = .Running) (inputs : MulInputs s) :
    ∃ events, Replay (Text.program base .multiply) s ScalarMul.ARM64.code events
        (ScalarMul.ARM64.execute s) ∧
      LinkedRun base s events (ScalarMul.ARM64.execute s) ∧
      events.length = 224 ∧ ScalarMul.ARM64.effect s (ScalarMul.ARM64.execute s) := by
  have effect := ScalarMul.ARM64.serial s inputs
  have ready : (ScalarMul.ARM64.execute s).status = .Running := by
    obtain ⟨_, _, _, _, same, _⟩ := effect
    exact same.trans live
  have start : s.pc = base + mulDelta + BitVec.ofNat 64 0 := by simpa using cursor
  obtain ⟨events, replay⟩ := fragment_replay ScalarMul.ARM64.checkedCode.2 start loaded ready
  exact ⟨events, replay,
    replay_linked (routine := Text.multiply) replay (checkStraightLine_permitted ScalarMul.ARM64.checkedCode.2),
    replay.event_count.trans ScalarMul.ARM64.checkedCode.1, effect⟩

theorem add_body {base : Addr} (s : Arm64.State)
    (cursor : s.pc = base + addDelta)
    (loaded : (Text.program base .addition).CodeLoaded s.mem)
    (live : s.status = .Running) (input : Crypto.Ed25519.ScalarAdd.ARM64.Access s) :
    let out := Crypto.Ed25519.ScalarAdd.ARM64.execute s
    ∃ events, Replay (Text.program base .addition) s Crypto.Ed25519.ScalarAdd.ARM64.code events out ∧
      LinkedRun base s events out ∧ events.length = 24 ∧
      out.mem = writeLimbs s.mem (s.readReg64 .x3)
        (selectLimbs (readLimbs s.mem (s.readReg64 .x0)) (readLimbs s.mem (s.readReg64 .x1))
          (readLimbs s.mem (s.readReg64 .x2))) ∧
      out.status = s.status ∧ out.pc = s.readReg64 .lr ∧ out.sp = s.sp := by
  have effect := Crypto.Ed25519.ScalarAdd.ARM64.serial_effect s input
  obtain ⟨events, run⟩ := Crypto.Ed25519.ScalarAdd.ARM64.actual_run (base + addDelta) s cursor loaded (effect.2.1.trans live)
  exact ⟨events, run, replay_linked (routine := Text.addition) run
    (checkStraightLine_permitted Crypto.Ed25519.ScalarAdd.ARM64.verified_code.2.1),
    run.event_count.trans Crypto.Ed25519.ScalarAdd.ARM64.verified_code.1,
    effect.1, effect.2.1, effect.2.2.1, effect.2.2.2.1⟩

theorem branch_target {base : Addr} {s : Arm64.State} {off : Nat} (target : Addr)
    (cursor : s.pc = base + BitVec.ofNat 64 off) :
    (linkedBranch s (target - BitVec.ofNat 64 off)).pc = base + target := by
  rw [(linkedBranch_effect s _).target, cursor]
  bv_omega

theorem branch_return {base : Addr} {s : Arm64.State} {off : Nat} (delta : Addr)
    (cursor : s.pc = base + BitVec.ofNat 64 off) :
    (linkedBranch s delta).readReg64 .lr = base + BitVec.ofNat 64 (off + 4) := by
  rw [(linkedBranch_effect s _).link, cursor, BitVec.ofNat_add, BitVec.add_assoc]

theorem multiply_call {base : Addr} {s : Arm64.State} {off : Nat}
    (cursor : s.pc = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64)
    (decoded : decodeAt program off = some (.bl (mulDelta - BitVec.ofNat 64 off)))
    (loadEntry : (program base).CodeLoaded s.mem)
    (loadMultiply : (Text.program base .multiply).CodeLoaded s.mem)
    (live : s.status = .Running)
    (input : MulInputs (linkedBranch s (mulDelta - BitVec.ofNat 64 off))) :
    let branch := linkedBranch s (mulDelta - BitVec.ofNat 64 off)
    let out := ScalarMul.ARM64.execute branch
    ∃ events, LinkedRun base s (instructionObservation (.bl (mulDelta - BitVec.ofNat 64 off)) s :: events) out ∧
      Replay (Text.program base .multiply) branch ScalarMul.ARM64.code events out ∧
      events.length = 224 ∧ ScalarMul.ARM64.effect branch out ∧
      out.pc = base + BitVec.ofNat 64 (off + 4) ∧ out.status = .Running ∧ out.sp = s.sp := by
  let delta := mulDelta - BitVec.ofNat 64 off
  let branch := linkedBranch s delta
  have unchanged := linkedBranch_effect s delta
  have loaded : (Text.program base .multiply).CodeLoaded branch.mem := by
    rw [unchanged.memory]
    exact loadMultiply
  have awake : branch.status = .Running := unchanged.status.trans live
  have enter := replay_entry_call cursor fits decoded loadEntry live
  obtain ⟨events, replay, run, count, action⟩ :=
    multiply_body branch (branch_target mulDelta cursor) loaded awake input
  have ⟨_, _, _, returns, staysLive, _⟩ := action
  exact ⟨events, enter.append run, replay, count, action,
    returns.trans (branch_return delta cursor), staysLive.trans awake, (mul_sp branch).trans (branch_sp s delta)⟩

theorem addition_call {base : Addr} {s : Arm64.State} {off : Nat}
    (cursor : s.pc = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64)
    (decoded : decodeAt program off = some (.bl (addDelta - BitVec.ofNat 64 off)))
    (loadEntry : (program base).CodeLoaded s.mem)
    (loadAddition : (Text.program base .addition).CodeLoaded s.mem)
    (live : s.status = .Running)
    (input : Crypto.Ed25519.ScalarAdd.ARM64.Access (linkedBranch s (addDelta - BitVec.ofNat 64 off))) :
    let branch := linkedBranch s (addDelta - BitVec.ofNat 64 off)
    let out := Crypto.Ed25519.ScalarAdd.ARM64.execute branch
    ∃ events, LinkedRun base s (instructionObservation (.bl (addDelta - BitVec.ofNat 64 off)) s :: events) out ∧
      Replay (Text.program base .addition) branch Crypto.Ed25519.ScalarAdd.ARM64.code events out ∧
      events.length = 24 ∧
      out.mem = writeLimbs s.mem (s.readReg64 .x3)
        (selectLimbs (readLimbs s.mem (s.readReg64 .x0)) (readLimbs s.mem (s.readReg64 .x1))
          (readLimbs s.mem (s.readReg64 .x2))) ∧
      out.pc = base + BitVec.ofNat 64 (off + 4) ∧ out.status = .Running ∧ out.sp = s.sp := by
  let delta := addDelta - BitVec.ofNat 64 off
  let branch := linkedBranch s delta
  have unchanged := linkedBranch_effect s delta
  have loaded : (Text.program base .addition).CodeLoaded branch.mem := by
    rw [unchanged.memory]
    exact loadAddition
  have awake : branch.status = .Running := unchanged.status.trans live
  have enter := replay_entry_call cursor fits decoded loadEntry live
  obtain ⟨events, replay, run, count, memory, staysLive, returns, stack⟩ :=
    add_body branch (branch_target addDelta cursor) loaded awake input
  have r0 : branch.readReg64 .x0 = s.readReg64 .x0 := branch_gpr s delta 0 (by decide)
  have r1 : branch.readReg64 .x1 = s.readReg64 .x1 := branch_gpr s delta 1 (by decide)
  have r2 : branch.readReg64 .x2 = s.readReg64 .x2 := branch_gpr s delta 2 (by decide)
  have r3 : branch.readReg64 .x3 = s.readReg64 .x3 := branch_gpr s delta 3 (by decide)
  have writeResult := memory
  rw [unchanged.memory, r0, r1, r2, r3] at writeResult
  exact ⟨events, enter.append run, replay, count, writeResult,
    returns.trans (branch_return delta cursor), staysLive.trans awake, stack.trans (branch_sp s delta)⟩

end Crypto.Ed25519.ScalarReduce.ARM64
