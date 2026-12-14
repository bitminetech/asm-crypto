import Proofs.BlsFp12MulStandard.ARMArguments
import Proofs.BlsFp12MulStandard.ARMInvocation

namespace Crypto.BlsFp12MulStandard.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsFp6Inverse.ARM64 (childBase)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay routineImage decodeAt checkStraightLine checkStraightLine_permitted
  fragment_replay call_state)

def wrapperImage := routineImage arm64Instructions

abbrev Checked (off : Nat) (ops : List Instr) := checkStraightLine wrapperImage off ops = true

def checkStages (start : Nat) : List (Site × Nat) → Bool
  | [] => start == 184
  | (site, offset) :: tail =>
    (start + 4 * (arguments site).length == offset) &&
    decide (offset < 220 ∧ offset % 4 = 0) &&
    checkStraightLine wrapperImage start (arguments site) &&
    (decodeAt wrapperImage offset == some (call site offset)) &&
    checkStages (offset + 4) tail

theorem enter_checked : Checked 0 enter := by decide +kernel
theorem leave_checked : Checked 184 leave := by decide +kernel
theorem stages_checked : checkStages 44 stages = true := by decide +kernel

theorem wrapper_fragment {base : Address} {s : State} {off : Nat} {ops : List Instr}
    (checked : Checked off ops) (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : (runDecoded ops s).status = .Running) :
    ∃ trace, Replay (imageAt base .wrapper) s ops trace (runDecoded ops s) ∧
      LinkedExecution (imageAt base) s trace (runDecoded ops s) := by
  obtain ⟨trace, replay⟩ := fragment_replay checked pc loaded live
  exact ⟨trace, replay, replay_linked (routine := Image.wrapper) replay (checkStraightLine_permitted checked)⟩

def entered (site : Site) (offset : Nat) (s : State) : State :=
  execute (call site offset) (runDecoded (arguments site) s)

theorem branch_reg (s : State) (d : Address) (r : BitVec 5) (safe : r ≠ 30#5) :
    (execute (.bl d) s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  rw [call_state]
  simp [State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, safe]

private theorem branch_link (s : State) (d : Address) :
    (execute (.bl d) s).readReg64 .lr = s.pc + 4#64 := by
  rw [call_state]
  simp [State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]

private theorem callee_address (base : Address) (offset : Nat) (delta : Int) :
    base + BitVec.ofNat 64 offset + BitVec.ofInt 64 (delta - offset) =
      childBase base delta := by
  unfold childBase
  rw [BitVec.add_assoc, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
  congr 2
  omega

theorem Pointer.offset_eq (p : Pointer) : p.offset = (if p.group = .sums then 576 + 288 * p.index.val else 288 * p.index.val) := by
  cases p with
  | source x => cases x <;> rfl
  | target x => cases x <;> rfl

theorem Pointers.layout_address {origin current : State} (pointers : Pointers origin current)
    (p : Pointer) : argumentAddress current p = p.address (layout origin) := by
  rw [pointers.address, Pointer.address, Layout.address, Pointer.offset_eq]
  cases p.group <;> simp [layout, BitVec.ofNat_add, BitVec.add_assoc]

structure Entered (base : Address) (origin entry : State) (site : Site) (offset : Nat) : Prop where
  pc : entry.pc = childBase base site.operation.armDelta
  link : entry.readReg64 .lr = base + BitVec.ofNat 64 (offset + 4)
  linkAligned : (entry.readReg64 .lr).toNat % 4 = 0
  live : entry.status = .Running
  pointers : Pointers origin entry
  argument0 : ∀ a, site.arguments[0]? = some a → entry.readReg64 .x0 = a.address (layout origin)
  argument1 : ∀ a, site.arguments[1]? = some a → entry.readReg64 .x1 = a.address (layout origin)
  argument2 : ∀ a, site.arguments[2]? = some a → entry.readReg64 .x2 = a.address (layout origin)

structure Dispatch (base : Address) (origin before : State) (site : Site) (offset : Nat) (trace : List InstructionObservation) : Prop where
  walk : LinkedExecution (imageAt base) before trace (entered site offset before)
  args : Entered base origin (entered site offset before) site offset
  memory : (entered site offset before).mem = before.mem
  observations : trace = Crypto.HMACSHA256.ARM64.decodedEvents (arguments site) before ++
    [instructionObservation (call site offset) (runDecoded (arguments site) before)]

set_option maxHeartbeats 1600000 in
theorem dispatch {base : Address} {origin before : State} {start offset : Nat} {site : Site}
    {rest : List (Site × Nat)}
    (pointers : Pointers origin before) (pc : before.pc = base + BitVec.ofNat 64 start)
    (live : before.status = .Running) (aligned : base.toNat % 4 = 0)
    (loaded : (imageAt base .wrapper).CodeLoaded before.mem)
    (checked : checkStages start ((site, offset) :: rest) = true) :
    ∃ trace, Dispatch base origin before site offset trace := by
  simp only [checkStages, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨stride, fits, wordAligned⟩, argsCode⟩, branchCode⟩, _⟩ := checked
  let setup := runDecoded (arguments site) before
  let delta := BitVec.ofInt 64 (site.operation.armDelta - offset)
  have effect := arguments_effect site before
  have liveArgs : setup.status = .Running := effect.status.trans live
  have atCall : setup.pc = base + BitVec.ofNat 64 offset := by
    rw [effect.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have count : (arguments site).length = site.arguments.length := by
      rcases site with ⟨out, op⟩
      cases op <;> rfl
    rw [← count, stride]
  obtain ⟨trace, replay, frontPath⟩ := wrapper_fragment argsCode pc loaded liveArgs
  have jump := linked_call atCall (by omega : offset < 2^64) liveArgs (frontPath.keeps_code loaded) branchCode
  have link : (entered site offset before).readReg64 .lr = base + BitVec.ofNat 64 (offset + 4) := by
    change (execute (.bl delta) setup).readReg64 .lr = _
    rw [branch_link, atCall, BitVec.ofNat_add, BitVec.add_assoc]
  have argc : Entered base origin (entered site offset before) site offset := by
    refine ⟨?_, link, ?_, liveArgs, ?_, ?_, ?_, ?_⟩
    · change (execute (.bl delta) setup).pc = _
      rw [call_state]
      change setup.pc + delta = _
      rw [atCall]
      exact callee_address _ _ _
    · rw [link, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show offset + 4 < 2^64 by omega),
        Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, aligned]
      omega
    · refine ⟨?_, ?_, ?_, effect.stack.trans pointers.work⟩
      · change (execute (.bl delta) setup).readReg64 (.gpr 20#5) = _
        exact (branch_reg _ _ _ (by decide)).trans (effect.input.trans pointers.input)
      · change (execute (.bl delta) setup).readReg64 (.gpr 21#5) = _
        exact (branch_reg _ _ _ (by decide)).trans (effect.other.trans pointers.other)
      · change (execute (.bl delta) setup).readReg64 (.gpr 19#5) = _
        exact (branch_reg _ _ _ (by decide)).trans (effect.result.trans pointers.result)
    · intro a index
      change (execute (.bl delta) setup).readReg64 (.gpr 0#5) = _
      exact (branch_reg _ _ _ (by decide)).trans ((effect.argument0 a index).trans (pointers.layout_address a))
    · intro a index
      change (execute (.bl delta) setup).readReg64 (.gpr 1#5) = _
      exact (branch_reg _ _ _ (by decide)).trans ((effect.argument1 a index).trans (pointers.layout_address a))
    · intro a index
      change (execute (.bl delta) setup).readReg64 (.gpr 2#5) = _
      exact (branch_reg _ _ _ (by decide)).trans ((effect.argument2 a index).trans (pointers.layout_address a))
  exact ⟨_, frontPath.append jump, argc, effect.memory, by rw [replay.decoded_events]; rfl⟩

end Crypto.BlsFp12MulStandard.ARM64
