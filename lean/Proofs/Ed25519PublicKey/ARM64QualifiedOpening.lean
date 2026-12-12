import Proofs.Poly1305.ARM64MacTraceModel
import Proofs.Ed25519PublicKey.ARM64QualifiedEntry
import Proofs.ARM64.LinkedExecution

namespace Crypto.Ed25519.PublicKey.ARM64.Qualified

open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (Operation PureOperation LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (Replay enter_caller fragment_replay checkStraightLine
  checkStraightLine_permitted decodeAt)

def expandEntry (s : State) : State :=
  linkedBranch (runDecoded expandSetup (runDecoded save s)) (832#64 - 44#64)

structure Opening (base : BitVec 64) (s : State) where
  entry : s.pc = base
  alive : s.status = .Running
  text : (program base).CodeLoaded s.mem
  aligned : s.spAligned = true
  frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64
  write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

structure ExpandEntryABI (base : BitVec 64) (s entered : State) : Prop where
  pc : entered.pc = base + 832#64
  link : entered.readReg64 .lr = base + 48#64
  alive : entered.status = .Running
  sp : entered.sp = s.sp - 288#64
  seed : entered.readReg64 .x0 = s.readReg64 .x0
  expanded : entered.readReg64 .x1 = s.sp - 288#64
  savedOutput : entered.readReg64 .x19 = s.readReg64 .x1

private theorem enter_effect {base : BitVec 64} {s : State} (openCall : Opening base s) :
    let after := runDecoded save s
    after.pc = base + 32#64 ∧ after.status = .Running ∧
      after.sp = s.sp - 288#64 ∧ after.readReg64 .x0 = s.readReg64 .x0 ∧
      after.readReg64 .x1 = s.readReg64 .x1 := by
  unfold save
  rw [enter_caller s 192#12 openCall.aligned openCall.frameAligned openCall.write]
  refine ⟨?_, openCall.alive, ?_, rfl, rfl⟩
  · change s.pc + 28#64 + 4#64 = _
    rw [openCall.entry, BitVec.add_assoc]
    rfl
  · change s.sp - 96#64 - 192#64 = _
    rw [BitVec.sub_sub]
    rfl

private theorem setup_control (s : State) :
    let after := runDecoded expandSetup s
    after.pc = s.pc + 12#64 ∧ after.status = s.status := by
  constructor
  · change s.pc + 4#64 + 4#64 + 4#64 = _
    bv_omega
  · rfl

private theorem bindAfterSave {base : BitVec 64} {s saved : State}
    (pc : saved.pc = base + 32#64) (alive : saved.status = .Running)
    (sp : saved.sp = s.sp - 288#64) (input : saved.readReg64 .x0 = s.readReg64 .x0)
    (output : saved.readReg64 .x1 = s.readReg64 .x1) :
    ExpandEntryABI base s (linkedBranch (runDecoded expandSetup saved) (832#64 - 44#64)) := by
  let site := runDecoded expandSetup saved
  let entry := linkedBranch site (832#64 - 44#64)
  have setup := expandSetup_effect saved
  have control := setup_control saved
  have branch := linkedBranch_effect site (832#64 - 44#64)
  have atCall : site.pc = base + 44#64 := by
    rw [show site.pc = saved.pc + 12#64 from control.1, pc, BitVec.add_assoc]
    rfl
  have target : entry.pc = base + 832#64 := by
    rw [show entry.pc = _ from branch.target, atCall, BitVec.add_assoc]
    rfl
  have link : entry.readReg64 .lr = base + 48#64 := by
    rw [show entry.readReg64 .lr = _ from branch.link, atCall, BitVec.add_assoc]
    rfl
  exact ⟨target, link, branch.status.trans (control.2.trans alive), setup.2.2.2.1.trans sp,
    setup.1.trans input, setup.2.1.trans sp, setup.2.2.1.trans output⟩

theorem opening_binds_expand {base : BitVec 64} {s : State}
    (openCall : Opening base s) : ExpandEntryABI base s (expandEntry s) :=
  let status := enter_effect openCall
  bindAfterSave status.1 status.2.1 status.2.2.1 status.2.2.2.1 status.2.2.2.2

abbrev rootImage (base : BitVec 64) (_ : Unit) := program base

theorem fragment {base : BitVec 64} {s : State} {offset : Nat} {ops : List Instr}
    (decoded : checkStraightLine program offset ops = true) (pc : s.pc = base + BitVec.ofNat 64 offset)
    (text : (program base).CodeLoaded s.mem) (live : (runDecoded ops s).status = .Running) :
    ∃ trace, LinkedExecution (rootImage base) s trace (runDecoded ops s) := by
  obtain ⟨trace, replay⟩ := fragment_replay decoded pc text live
  exact ⟨trace, replay_linked (routine := ()) replay (checkStraightLine_permitted decoded)⟩

theorem fragment_exact {base : BitVec 64} {s : State} {offset : Nat} {ops : List Instr}
    (decoded : checkStraightLine program offset ops = true) (pc : s.pc = base + BitVec.ofNat 64 offset)
    (text : (program base).CodeLoaded s.mem) (live : (runDecoded ops s).status = .Running) :
    LinkedExecution (rootImage base) s (Crypto.HMACSHA256.ARM64.decodedEvents ops s) (runDecoded ops s) := by
  obtain ⟨_, replay⟩ := fragment_replay decoded pc text live
  exact replay.decoded_events ▸ replay_linked (routine := ()) replay (checkStraightLine_permitted decoded)

theorem single {base : BitVec 64} {s : State} {offset : Nat} {op : Instr}
    (decoded : decodeAt program offset = some op) (fits : offset < 2^64)
    (allowed : Operation op) (pc : s.pc = base + BitVec.ofNat 64 offset)
    (text : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (next : (execute op s).status = .Running) :
    LinkedExecution (rootImage base) s [instructionObservation op s] (execute op s) := by
  have atOffset : (s.pc - base).toNat = offset := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have site : (program base).fetch s.pc = some op := by
    change ((program base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
    rw [atOffset]
    exact decoded
  exact .step (routine := ()) allowed live site (loaded_fetch_of_fetch text site) (.nil _ next)

private theorem nopPure : PureOperation .nop := by
  constructor <;> intro s <;> cases s <;> rfl

def openingEvents (s : State) :=
  decodedEvents save s ++ decodedEvents (expandSetup ++ [.bl (832#64 - 44#64)]) (runDecoded save s)

set_option maxRecDepth 65536 in
theorem opening_trace {base : BitVec 64} {s : State} (openCall : Opening base s) :
    LinkedExecution (rootImage base) s (openingEvents s) (expandEntry s) ∧ (openingEvents s).length = 12 := by
  let saved := runDecoded save s
  let mov := Instr.logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0
  let add := Instr.addSubImm .W64 .ADD .x1 .sp 0#12 false
  let first := execute mov saved
  let second := execute .nop first
  let site := execute add second
  have savedState := enter_effect openCall
  have head := fragment_exact entry_decodes.1 (by simpa using openCall.entry) openCall.text savedState.2.1
  have mov_pc : first.pc = base + BitVec.ofNat 64 36 := by
    change saved.pc + 4#64 = _
    rw [savedState.1, BitVec.add_assoc]
    rfl
  have nop_pc : second.pc = base + BitVec.ofNat 64 40 := by
    change first.pc + 4#64 = _
    rw [mov_pc, BitVec.add_assoc]
    rfl
  have site_pc : site.pc = base + BitVec.ofNat 64 44 := by
    change second.pc + 4#64 = _
    rw [nop_pc, BitVec.add_assoc]
    rfl
  have firstLive : first.status = .Running := savedState.2.1
  have secondLive : second.status = .Running := firstLive
  have siteLive : site.status = .Running := secondLive
  have movPath : LinkedExecution (rootImage base) saved [instructionObservation mov saved] first :=
    single (offset := 32) (by decide +kernel) (by decide) (.localStep (by decide +kernel))
      savedState.1 (head.keeps_code openCall.text) savedState.2.1 firstLive
  have nopPath : LinkedExecution (rootImage base) first [instructionObservation .nop first] second :=
    single (by decide +kernel) (by decide) (.pure nopPure) mov_pc
      ((head.append movPath).keeps_code openCall.text) firstLive secondLive
  have addPath : LinkedExecution (rootImage base) second [instructionObservation add second] site :=
    single (by decide +kernel) (by decide) (.localStep (by decide +kernel)) nop_pc
      (((head.append movPath).append nopPath).keeps_code openCall.text) secondLive siteLive
  have toCall := ((head.append movPath).append nopPath).append addPath
  have callPath : LinkedExecution (rootImage base) site
      [instructionObservation (.bl (832#64 - 44#64)) site] (expandEntry s) :=
    single (by decide +kernel) (by decide) (.call _) site_pc
      (toCall.keeps_code openCall.text) siteLive siteLive
  exact ⟨by simpa only [openingEvents, List.append_assoc] using toCall.append callPath, rfl⟩

end Crypto.Ed25519.PublicKey.ARM64.Qualified
