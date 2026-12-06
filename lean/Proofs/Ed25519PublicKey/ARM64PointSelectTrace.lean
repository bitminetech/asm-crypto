import Proofs.Ed25519PublicKey.ARM64PointSelectReplay

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation DataAccess instructionObservation dataAccesses
  addWithCarry64_add runDecoded)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.Reference.SHA512Block (Word)

def observeDecoded : List Arm64.Instr → Arm64.State → List InstructionObservation
  | [], _ => []
  | instruction :: tail, s => instructionObservation instruction s ::
      observeDecoded tail (Arm64.execInstWithSvc Arm64.noSyscalls instruction s)

def selectTrace (pc sp : Word) (i : Fin 16) : List InstructionObservation :=
  let l := sp + wordOffset i.val
  let r := sp + (wordOffset i.val + 128#64)
  [⟨pc, pc + 4#64, sp, sp, [⟨false, l, 8⟩]⟩,
    ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩,
    ⟨pc + 8#64, pc + 12#64, sp, sp, [⟨false, r, 8⟩]⟩,
    ⟨pc + 12#64, pc + 16#64, sp, sp, []⟩,
    ⟨pc + 16#64, pc + 20#64, sp, sp, []⟩,
    ⟨pc + 20#64, pc + 24#64, sp, sp, []⟩,
    ⟨pc + 24#64, pc + 28#64, sp, sp, [⟨true, l, 8⟩]⟩,
    ⟨pc + 28#64, pc + 32#64, sp, sp, []⟩,
    ⟨pc + 32#64, pc + 36#64, sp, sp, []⟩,
    ⟨pc + 36#64, pc + (if i.val + 1 < 16 then 0#64 else 40#64), sp, sp, []⟩]

private theorem indexBump (i : Fin 16) : wordOffset i.val + 8#64 = wordOffset (i.val + 1) := by
  unfold wordOffset
  rw [Nat.mul_succ, BitVec.ofNat_add]

private theorem selectFlag (i : Fin 16) :
    Arm64.ConditionHolds .CC (Arm64.AddWithCarry64 (wordOffset (i.val + 1)) 18446744073709551487#64 true).2 =
      decide (i.val + 1 < 16) := by revert i; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem selectWord_observes (s : Arm64.State) (i : Fin 16) (ready : SelectGrant s)
    (cursor : s.readReg64 .x10 = wordOffset i.val) :
    observeDecoded mulSelectWord s = selectTrace s.pc s.sp i := by
  obtain ⟨aligned, left, right, write⟩ := ready
  unfold Arm64.State.spAligned at aligned
  have idx : s.regs.regs 10#5 = wordOffset i.val := cursor
  simp (config := {decide := true}) [selectAddress, selectOther, Arm64.State.readReg64, Arm64.RegFile.read,
    idx] at left right write
  by_cases more : i.val + 1 < 16 <;>
    simp (config := {decide := true}) [observeDecoded, selectTrace, instructionObservation, dataAccesses,
      mulSelectWord, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execStr, Arm64.execLogicalShift,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.evalAddrMode, Arm64.extendVal, Arm64.State.spAligned, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg, Arm64.State.readReg64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC,
      Arm64.State.setMem, Arm64.State.setPState, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.MemWidth.bytes,
      addWithCarry64_add, aligned, left, right, write, idx, indexBump, selectFlag, more, BitVec.add_assoc]

theorem selectWord_public {s t : Arm64.State} {i : Fin 16}
    (left : SelectGrant s) (right : SelectGrant t)
    (si : s.readReg64 .x10 = wordOffset i.val) (ti : t.readReg64 .x10 = wordOffset i.val)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    observeDecoded mulSelectWord s = observeDecoded mulSelectWord t := by
  rw [selectWord_observes s i left si, selectWord_observes t i right ti, pc, stack]

open Crypto.Poly1305.ARM64 (Replay checkStraightLine_permitted fragment_replay)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)

theorem observations_exact {image : Arm64.Program} {s out : Arm64.State} {code : List Arm64.Instr}
    {events : List InstructionObservation} (ran : Replay image s code events out) :
    events = observeDecoded code s := by
  induction ran with
  | nil => rfl
  | step _ _ _ _ ih => simp only [observeDecoded, ih]; rfl

def selectLoopCode : Nat → List Arm64.Instr
  | 0 => []
  | n + 1 => selectLoopCode n ++ mulSelectWord

def selectLoopTrace (pc sp : Word) : Nat → List InstructionObservation
  | 0 => []
  | n + 1 => if valid : n < 16 then selectLoopTrace pc sp n ++ selectTrace pc sp ⟨n, valid⟩
    else selectLoopTrace pc sp n

private theorem selector_checked :
    Crypto.Poly1305.ARM64.checkStraightLine pointMulProgram 264 mulSelectWord = true :=
  pointMul_decodes.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem selectLoop_replaysPublic (base : Word) (s : Arm64.State) (pick : Bool) (inv : SelectInput s pick)
    (pc : s.pc = base + 264#64) (loaded : (pointMulProgram base).CodeLoaded s.mem)
    (live : s.status = .Running) (n : Nat) (bound : n ≤ 16) :
    Replay (pointMulProgram base) s (selectLoopCode n) (selectLoopTrace s.pc s.sp n) (selectPrefix s n) := by
  induction n with
  | zero => exact .nil s live
  | succ n ih =>
    let mid := selectPrefix s n
    let i : Fin 16 := ⟨n, by omega⟩
    have before := selectPrefix_effect s pick inv n (by omega)
    have after := selectPrefix_effect s pick inv (n+1) bound
    have atLoop : mid.pc = s.pc := by
      rw [show mid.pc = _ from before.pc, if_pos (by omega), BitVec.add_zero]
    have next : mid.pc = base + BitVec.ofNat 64 264 := atLoop.trans pc
    have prev := ih (by omega)
    have permitted : ∀ k, (selectLoopCode k).all Crypto.Poly1305.ARM64.localInstruction = true := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp [selectLoopCode, ih, checkStraightLine_permitted selector_checked]
    have stillMapped := prev.keeps_code (permitted n) loaded
    obtain ⟨actual, replay⟩ := fragment_replay selector_checked next stillMapped (after.status.trans live)
    have lhs : selectAddress mid = s.sp + wordOffset n := by rw [selectAddress, before.stack, before.cursor]
    have rhs : selectOther mid = s.sp + (wordOffset n + 128#64) := by rw [selectOther, before.stack, before.cursor]
    have access : SelectGrant mid := by
      constructor
      · unfold Arm64.State.spAligned
        rw [before.stack]
        exact inv.aligned
      · rw [lhs, before.memory]
        exact writeWords_canRead _ _ _ _ _ _ (inv.readable i)
      · rw [rhs, before.memory]
        exact writeWords_canRead _ _ _ _ _ _ (inv.right i)
      · rw [lhs, before.memory, writeWords_canWrite]
        exact inv.write i
    have events : actual = selectTrace s.pc s.sp i := by
      rw [observations_exact replay, selectWord_observes mid i access before.cursor, atLoop, before.stack]
    rw [events] at replay
    rw [selectLoopTrace, dif_pos (show n < 16 from i.isLt)]
    exact prev.append replay

end Crypto.Ed25519.PublicKey.ARM64
