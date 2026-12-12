import Proofs.BlsFp2SubStandard.ARMResources
import Proofs.Ed25519PublicKey.ARM64AddressGeometry

set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

namespace Crypto.BlsFp2SubStandard.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.HMACSHA256 (regionSlice)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Poly1305.ARM64 (Replay call_state)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)

def invoke (hi : Bool) (base : Word) (s : State) : State :=
  (s.writeReg64 .lr (base + if hi then 48#64 else 32#64)).setPC (scalarBase base)

def startLow (base : Word) (s : State) : State := invoke false base (entered s)

def finishChild (s : State) : State :=
  runDecoded Crypto.BlsFpSub.ARM64.Standard.fullCode s

def startHigh (base : Word) (s : State) : State := invoke true base (setUpper (finishChild (startLow base s)))

def finish (base : Word) (s : State) : State := returned (finishChild (startHigh base s))

structure Routes {base : Word} (c : Call base) where
  prologue : List InstructionObservation
  lowEvents : List InstructionObservation
  middle : List InstructionObservation
  highEvents : List InstructionObservation
  epilogue : List InstructionObservation
  entryReplay : Replay (wrapper base) c.cpu enter prologue (entered c.cpu)
  middleReplay : Replay (wrapper base) (finishChild (startLow base c.cpu)) upperArgs middle
    (setUpper (finishChild (startLow base c.cpu)))
  exitReplay : Replay (wrapper base) (finishChild (startHigh base c.cpu)) leave epilogue (finish base c.cpu)
  lowReady : Ready c false (startLow base c.cpu)
  highReady : Ready c true (startHigh base c.cpu)
  lowReplay : Replay (scalar base) (startLow base c.cpu) Crypto.BlsFpSub.ARM64.Standard.fullCode
    lowEvents (finishChild (startLow base c.cpu))
  highReplay : Replay (scalar base) (startHigh base c.cpu) Crypto.BlsFpSub.ARM64.Standard.fullCode
    highEvents (finishChild (startHigh base c.cpu))

def Routes.observations {base : Word} {c : Call base} (r : Routes c) : List InstructionObservation :=
  r.prologue ++ [instructionObservation (branch 28) (entered c.cpu)] ++ r.lowEvents ++
    r.middle ++ [instructionObservation (branch 44) (setUpper (finishChild (startLow base c.cpu)))] ++
    r.highEvents ++ r.epilogue

theorem Routes.count {base : Word} {c : Call base} (r : Routes c) :
    r.observations.length = enter.length + 1 + Crypto.BlsFpSub.ARM64.Standard.fullCode.length +
      upperArgs.length + 1 + Crypto.BlsFpSub.ARM64.Standard.fullCode.length + leave.length := by
  simp only [Routes.observations, List.length_append, List.length_singleton, r.entryReplay.event_count,
    r.middleReplay.event_count, r.exitReplay.event_count, r.lowReplay.event_count, r.highReplay.event_count]

theorem entered_fields (s : State) :
    (entered s).mem = savedMemory s ∧
    (entered s).status = s.status ∧
    (entered s).sp = (frame s).base ∧
    (entered s).pc = s.pc + 28#64 ∧
    (entered s).readReg64 .x0 = s.readReg64 .x0 ∧
    (entered s).readReg64 .x1 = s.readReg64 .x1 ∧
    (entered s).readReg64 .x2 = s.readReg64 .x2 ∧
    (entered s).readReg64 .x19 = s.readReg64 .x0 ∧
    (entered s).readReg64 .x20 = s.readReg64 .x1 ∧
    (entered s).readReg64 .x21 = s.readReg64 .x2 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [entered, reserved, State.readReg64, State.writeReg64, State.setMem,
      State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x29, Arm64.Reg.x0, Arm64.Reg.x1,
      Arm64.Reg.x2, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21]

theorem invoke_reg (s : State) (base : Word) (hi : Bool) (r : BitVec 5) (notLink : r ≠ 30#5) :
    (invoke hi base s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  simp [invoke, State.readReg64, State.writeReg64, State.setPC, Arm64.RegFile.read,
    Arm64.RegFile.write, Arm64.Reg.lr, notLink]

theorem invoke_link (s : State) (base : Word) (hi : Bool) :
    (invoke hi base s).readReg64 .lr = base + if hi then 48#64 else 32#64 := by
  simp [invoke, State.readReg64, State.writeReg64, State.setPC, Arm64.RegFile.read,
    Arm64.RegFile.write, Arm64.Reg.lr]

theorem frame_align {base : Word} (c : Call base) :
    (c.cpu.sp - 48#64) &&& 15#64 = 0#64 := by
  exact Crypto.Ed25519.PublicKey.ARM64.subAligned _ 48 c.stackNoWrap (by decide) (beq_iff_eq.mp c.alignedSP)

theorem branch_align (base : Word) (aligned : base.toNat % 4 = 0) (hi : Bool) :
    (base + if hi then 48#64 else 32#64).toNat % 4 = 0 := by
  cases hi <;> simp [BitVec.toNat_add, Nat.mod_mod_of_dvd, Nat.add_mod, aligned]

theorem entry_path {base : Word} (c : Call base) :
    ∃ events, Replay (wrapper base) c.cpu enter events (entered c.cpu) ∧
      Path base c.cpu (events ++ [instructionObservation (branch 28) (entered c.cpu)]) (startLow base c.cpu) := by
  have writes (i : Fin 6) : c.cpu.mem.canWrite (c.cpu.sp - 48#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true :=
    caller_region_write _ _ c.stackExtent c.writeFrame _ _ (by change _ ≤ 48; omega)
  have effect := enter_effect c.cpu c.alignedSP (frame_align c) writes
  obtain ⟨events, replay, first⟩ := wrapper_path checked_fragments.1
    (by simpa using c.pc) c.wrapperLoaded ((congrArg State.status effect).trans c.live)
  rw [effect] at replay first
  have pc : (entered c.cpu).pc = base + BitVec.ofNat 64 28 := by rw [(entered_fields _).2.2.2.1, c.pc]
  have live : (entered c.cpu).status = .Running := c.live
  have taken := branch_path pc (by decide) checked_fragments.2.1
    (first.keeps_code c.wrapperLoaded) live
  rw [branch_effect pc (.inl rfl)] at taken
  exact ⟨events, replay, first.append taken⟩

theorem first_ready {base : Word} (c : Call base)
    {events : List InstructionObservation} (path : Path base c.cpu events (startLow base c.cpu)) :
    Ready c false (startLow base c.cpu) := by
  have fields := entered_fields c.cpu
  have mem : (startLow base c.cpu).mem = savedMemory c.cpu := rfl
  refine ⟨rfl, path.keeps_code c.scalarLoaded, c.live, ?_, ?_, ?_,
    beq_iff_eq.mpr (frame_align c), ?_, path.keeps_permissions, ?_, ?_, ?_, ?_⟩
  · simpa [startLow, lane, left, offset, regionSlice] using
      (invoke_reg (entered c.cpu) base false 0#5 (by decide)).trans fields.2.2.2.2.1
  · simpa [startLow, lane, right, offset, regionSlice] using
      (invoke_reg (entered c.cpu) base false 1#5 (by decide)).trans fields.2.2.2.2.2.1
  · simpa [startLow, lane, dst, offset, regionSlice] using
      (invoke_reg (entered c.cpu) base false 2#5 (by decide)).trans fields.2.2.2.2.2.2.1
  · rw [startLow, invoke_link]
    exact branch_align base c.alignedCode false
  · intro p grant
    rw [mem, savedMemory]
    exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ grant
  · rw [mem]
    exact lane_kept _ (frame c.cpu) (left c.cpu) _ 6 (by change 48 ≤ 48; omega) c.stackExtent c.leftExtent rfl c.stackLeft false
  · rw [mem]
    exact lane_kept _ (frame c.cpu) (right c.cpu) _ 6 (by change 48 ≤ 48; omega) c.stackExtent c.rightExtent rfl c.stackRight false
  · rw [mem, savedMemory]
    have same := (Crypto.BlsFp2Add.read_words_after_disjoint_writes c.cpu.mem (frame c.cpu) (pool base)
      (fun i => c.cpu.readReg64 (savedRegister i)) 6 (by change 48 ≤ 48; omega) c.stackExtent c.poolExtent c.stackPool 0 (by change 48 ≤ 48; omega))
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at same
    exact same.trans c.modulusMatches

structure ChildEffects {base : Word} (c : Call base) (hi : Bool) (s out : State) : Prop where
  memory : out.mem = writeWords s.mem (lane (dst c.cpu) hi).base (answer c.cpu hi)
  pc : out.pc = s.readReg64 .lr
  stack : out.sp = s.sp
  live : out.status = s.status
  status : out.readReg64 .x0 = 0#64
  saved : RegisterFrame nativeSaved s out

open private serial_result from Proofs.BlsFpSub.ARMStandardEqual in
theorem child_effect {base : Word} {c : Call base} {hi : Bool} {s : State}
    (ready : Ready c hi s) : ChildEffects c hi s (finishChild s) := by
  obtain ⟨memory, status, ret, stack, live, _, saved⟩ := serial_result (childCall ready)
  refine ⟨?_, ret, stack, live, status, saved⟩
  change (finishChild s).mem = _
  change (finishChild s).mem = writeWords s.mem (s.readReg64 .x2)
      (Crypto.BlsFpSub.subtractResidues (readWords s.mem (s.readReg64 .x0)) (readWords s.mem (s.readReg64 .x1))) at memory
  rw [memory]
  change writeWords s.mem (s.readReg64 .x2)
     (Crypto.BlsFpSub.subtractResidues (readWords s.mem (s.readReg64 .x0)) (readWords s.mem (s.readReg64 .x1))) = _
  rw [ready.out, ready.a, ready.b, ready.valueA, ready.valueB]
  rfl

theorem finish_child_spec (s : State) :
    runDecoded Crypto.BlsFpSub.ARM64.Standard.fullCode s = finishChild s := rfl

attribute [irreducible] finishChild

end Crypto.BlsFp2SubStandard.ARM64
