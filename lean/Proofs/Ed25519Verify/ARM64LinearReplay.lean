import Proofs.Ed25519Verify.ARM64Compare
import Proofs.Ed25519Verify.ARM64Dispatch

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine fragment_replay localInstruction)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open EthLib.Base.ByteOrder (ofLE)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open private replayLocal replayEvents from Proofs.Ed25519Verify.ARM64RootEntry

private theorem linear_replay {base : BitVec 64} {s : State} {off : Nat} {ops : List Instr}
    (checked : checkStraightLine program off ops = true)
    (legal : ops.all localInstruction = true) (pc : s.pc = base + BitVec.ofNat 64 off)
    (code : (program base).CodeLoaded s.mem) (running : (runDecoded ops s).status = .Running) :
    ∃ events, LinkedExecution (rootImage base) s events (runDecoded ops s) ∧
      events.length = ops.length := by
  obtain ⟨events, replay⟩ := fragment_replay checked pc code running
  exact ⟨events, replayLocal replay legal, replay.event_count⟩

def FieldTransfer.site : FieldTransfer → Nat
  | .r => 112
  | .a => 128
  | .negX => 236
  | .negT => 268

set_option maxRecDepth 12000 in
theorem transfer_replay (f : FieldTransfer) {base : BitVec 64} {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 f.site)
    (code : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (grants : FieldCopyAccess s (s.readReg64 f.srcReg) (s.sp + f.offset)) :
    ∃ events, LinkedExecution (rootImage base) s events (runDecoded f.code s) ∧
      events.length = 4 := by
  have checked : checkStraightLine program f.site f.code = true := by cases f <;> decide +kernel
  have legal : f.code.all localInstruction = true := by cases f <;> decide +kernel
  have running := (fieldTransfer_effect f s grants).status.trans live
  obtain ⟨events, run, count⟩ := linear_replay checked legal pc code running
  exact ⟨events, run, count.trans (by cases f <;> rfl)⟩

set_option maxRecDepth 12000 in
theorem compare_replay {base : BitVec 64} {s : State}
    (pc : s.pc = base + 312#64) (code : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (grants : CompareAccess s) :
    ∃ events, LinkedExecution (rootImage base) s events
      (execute (.b 12) (runDecoded compareCode s)) ∧ events.length = 16 := by
  let t := runDecoded compareCode s
  have effect := compare_effect s grants
  have running : t.status = .Running := effect.status.trans live
  obtain ⟨events, run, count⟩ := linear_replay compare_decodes.1 (by decide +kernel) pc code running
  have nextPC : t.pc = base + 372#64 := by rw [effect.pc, pc, BitVec.add_assoc]; bv_omega
  have jump := oneStep (off := 372) (op := .b 12) (by decide) compare_decodes.2.1
    nextPC running running (run.keeps_code code) (.pure (operation_jump 12))
  exact ⟨_, run.append jump, by rw [List.length_append, count]; rfl⟩

set_option maxRecDepth 12000 in
theorem scalarReject_replay {base : BitVec 64} {s : State}
    (pc : s.pc = base + 376#64) (code : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (grant : s.mem.canWrite (s.readReg64 .x22) 8 = true) :
    ∃ events, LinkedExecution (rootImage base) s events (runDecoded scalarReject s) ∧ events.length = 2 :=
  linear_replay compare_decodes.2.2 (by decide +kernel) pc code ((scalarReject_effect s grant).status.trans live)

set_option maxRecDepth 12000 in
theorem scalarGate_replay {base : BitVec 64} {s : State}
    (pc : s.pc = base + 72#64) (code : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (grants : ScalarReads s)
    (literal : ofLE (fieldAt s (orderAddress s)) = ScalarAdd.order) :
    ∃ events, LinkedExecution (rootImage base) s events (scalarGate s) ∧ events.length = 10 := by
  let loaded := runDecoded orderLoad s
  let checked := runDecoded orderCheck loaded
  have firstEffect := loadedOrder s grants
  have secondEffect := checkedOrder loaded
  have ready1 : loaded.status = .Running := firstEffect.2.2.2.2.2.trans live
  have ready2 : checked.status = .Running := secondEffect.2.2.2.2.trans ready1
  obtain ⟨first, run1, count1⟩ := linear_replay (off := 72) (ops := orderLoad)
    (by decide +kernel) (by decide +kernel) pc code ready1
  have pc1 : loaded.pc = base + 92#64 := by
    change loaded.pc = _
    rw [firstEffect.2.2.1, pc, BitVec.add_assoc]
    bv_omega
  obtain ⟨second, run2, count2⟩ := linear_replay (off := 92) (ops := orderCheck)
    (by decide +kernel) (by decide +kernel) pc1 (run1.keeps_code code) ready2
  have pc2 : checked.pc = base + 108#64 := by
    change checked.pc = _
    rw [secondEffect.2.1, pc1, BitVec.add_assoc]
    bv_omega
  have next : (scalarGate s).status = .Running := (scalarGate_effect s grants literal).2.2.2.trans live
  have jump := oneStep (off := 108) (op := orderJump) (by decide) (by decide +kernel)
    pc2 ready2 next (run2.keeps_code (run1.keeps_code code)) (.pure (operation_bCond .CS 268))
  exact ⟨_, (run1.append run2).append jump, by simp only [List.length_append, count1, count2]; rfl⟩

set_option maxRecDepth 12000 in
theorem scalarGate_replay_exact {base : BitVec 64} {s : State}
    (pc : s.pc = base + 72#64) (code : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (grants : ScalarReads s)
    (literal : ofLE (fieldAt s (orderAddress s)) = ScalarAdd.order) :
    LinkedExecution (rootImage base) s (decodedEvents (orderLoad ++ orderCheck ++ [orderJump]) s) (scalarGate s) := by
  let loaded := runDecoded orderLoad s
  let checked := runDecoded orderCheck loaded
  have firstEffect := loadedOrder s grants
  have secondEffect := checkedOrder loaded
  have ready1 : loaded.status = .Running := firstEffect.2.2.2.2.2.trans live
  have ready2 : checked.status = .Running := secondEffect.2.2.2.2.trans ready1
  obtain ⟨first, replay1⟩ := fragment_replay (off := 72) (code := orderLoad)
    (by decide +kernel) pc code ready1
  have run1 := replayLocal replay1 (by decide +kernel)
  have pc1 : loaded.pc = base + 92#64 := by
    change loaded.pc = _
    rw [firstEffect.2.2.1, pc, BitVec.add_assoc]
    bv_omega
  obtain ⟨second, replay2⟩ := fragment_replay (off := 92) (code := orderCheck)
    (by decide +kernel) pc1 (run1.keeps_code code) ready2
  have run2 := replayLocal replay2 (by decide +kernel)
  have pc2 : checked.pc = base + 108#64 := by
    change checked.pc = _
    rw [secondEffect.2.1, pc1, BitVec.add_assoc]
    bv_omega
  have next : (scalarGate s).status = .Running := (scalarGate_effect s grants literal).2.2.2.trans live
  have jump := oneStep (off := 108) (op := orderJump) (by decide) (by decide +kernel)
    pc2 ready2 next (run2.keeps_code (run1.keeps_code code)) (.pure (operation_bCond .CS 268))
  rw [decodedEvents_append, decodedEvents_append, ← replayEvents replay1, ← replayEvents replay2]
  exact (run1.append run2).append jump

end Crypto.Ed25519.Verify.ARM64
