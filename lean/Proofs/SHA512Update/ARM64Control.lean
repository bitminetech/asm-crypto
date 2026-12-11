import Proofs.SHA512Update.ARM64Opening
import Proofs.SHA512Blocks.ARM64UpdateTailTrace
import Proofs.SHA512Blocks.ARM64OrdinaryResult

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath LinkedReplay)
open Crypto.SHA512Blocks.ARM64.Caller (linkLocal)
open Crypto.SHA512Block.ARM64 (updateShortCodeAt)
open Crypto.SHA512OneShot.ARM64 (BlockGate updateBlockGate_effect_at)

def alignmentGate : List Arm64.Instr :=
  [.logicalImm .W64 .ANDS .xzr .x20 7#64, .bCond .NE 96#64]

def blockGate := updateShortCodeAt 28#64

theorem alignment_checked : checkStraightLine program 140 alignmentGate = true := by decide +kernel
theorem block_checked : checkStraightLine program 148 blockGate = true := by decide +kernel

theorem alignment_effect (s : Arm64.State) :
    let t := runDecoded alignmentGate s
    t.pc = s.pc + (if s.readReg64 .x20 &&& 7#64 = 0#64 then 8#64 else 100#64) ∧
    t.regs = s.regs ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status := by
  by_cases aligned : s.regs.regs 20#5 &&& 7#64 = 0#64 <;>
    simp (config := {decide := true}) [alignmentGate, runDecoded, Arm64.execInstWithSvc,
      Arm64.execLogicalImm, Arm64.evalLogical, Arm64.State.readReg, Arm64.State.readReg64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.setPC, Arm64.State.setPState,
      Arm64.State.advancePC, Arm64.RegFile.read, Arm64.ConditionHolds, BitVec.add_assoc, aligned]

theorem routeAligned {base s} (pc : s.pc = base + 140#64) (live : s.status = .Running)
    (text : (program base).CodeLoaded s.mem) :
    let t := runDecoded alignmentGate s
    LinkedPath s t ∧ t.pc = base + (if s.readReg64 .x20 &&& 7#64 = 0#64 then 148#64 else 240#64) := by
  have view := alignment_effect s
  obtain ⟨_, phase⟩ := fragment_replay alignment_checked pc text (view.2.2.2.2.trans live)
  refine ⟨⟨_, LinkedReplay.from phase (linkLocal (checkStraightLine_permitted alignment_checked))⟩, ?_⟩
  rw [view.1, pc, BitVec.add_assoc]
  split <;> rfl

theorem routeBlocks {base s} (pc : s.pc = base + 148#64) (live : s.status = .Running)
    (text : (program base).CodeLoaded s.mem) :
    let t := runDecoded blockGate s
    LinkedPath s t ∧ BlockGate s t 32#64 ∧
      t.pc = base + (if s.readReg64 .x21 >>> 7 = 0#64 then 180#64 else 156#64) := by
  have view := updateBlockGate_effect_at s 28#64
  obtain ⟨_, phase⟩ := fragment_replay block_checked pc text (view.status.trans live)
  refine ⟨⟨_, LinkedReplay.from phase (linkLocal (checkStraightLine_permitted block_checked))⟩, view, ?_⟩
  unfold blockGate
  rw [view.cursor, pc, BitVec.add_assoc]
  split <;> rfl


open Crypto.HMACSHA256.ARM64 (restoreCode savedRegister)
open Crypto.SHA512Block.ARM64 (seedStatusZero restoreFromWords)
open Crypto.SHA512Blocks.ARM64.Caller (update_frame OrdinaryABI)

def finish (s : Arm64.State) := runDecoded (restoreCode 112#64) (runDecoded seedStatusZero s)

structure ReturnPlacement (entry s : Arm64.State) : Prop where
  bottom : (entry.sp - 112#64) &&& 15#64 = 0#64
  stack : s.sp = entry.sp - 112#64
  read : ∀ i : Fin 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true
  saved : ∀ i : Fin 12, s.mem.read64 (s.sp + BitVec.ofNat 64 (8 * i.val)) =
    entry.readReg64 (savedRegister i.val)

theorem status_checked : checkStraightLine program 208 seedStatusZero = true := by decide +kernel

theorem return_exact {base : Word} {entry s : Arm64.State}
    (pc : s.pc = base + 208#64) (live : s.status = .Running) (entryLive : entry.status = .Running)
    (text : (program base).CodeLoaded s.mem) (place : ReturnPlacement entry s) :
    LinkedPath s (finish s) ∧ (finish s).mem = s.mem ∧ OrdinaryABI entry (finish s) := by
  let ready := runDecoded seedStatusZero s
  have afterPC : ready.pc = base + 212#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have readyStack : ready.sp = entry.sp - 112#64 := place.stack
  have readyLive : ready.status = .Running := live
  have readyMem : ready.mem = s.mem := rfl
  have restored := restoreFromWords entry ready 112#64 place.bottom readyStack
    (by rw [readyMem, ← place.stack]; exact place.read)
    (by rw [readyMem, ← place.stack]; exact place.saved) (readyLive.trans entryLive.symm)
  obtain ⟨_, pre⟩ := fragment_replay status_checked pc text readyLive
  obtain ⟨_, leave⟩ := fragment_replay update_frame.2 afterPC
    (pre.keeps_code (checkStraightLine_permitted status_checked) text) (restored.status.trans entryLive)
  have status := Crypto.AES128CTR.ARM64.decoded_register_frame (fun r => r == 0) (restoreCode 112#64) ready (by decide +kernel)
  have z : (finish s).readReg64 .x0 = 0#64 := (status.regs 0#5 (by decide)).trans (show ready.readReg64 .x0 = 0#64 from rfl)
  exact ⟨⟨_, (LinkedReplay.from pre (linkLocal (checkStraightLine_permitted status_checked))).append
    (LinkedReplay.from leave (linkLocal (checkStraightLine_permitted update_frame.2)))⟩,
    restored.memory.trans readyMem, ⟨restored.stack, restored.returns, restored.registers, z, restored.status.trans entryLive⟩⟩

end Crypto.SHA512Update.ARM64
