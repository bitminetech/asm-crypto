import Proofs.Ed25519PublicKey.RISCV64CallerPowerOutput
import Proofs.Ed25519PublicKey.RISCV64PowerTableBinding
import Proofs.Ed25519PublicKey.RISCV64PowerABI

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess)

private abbrev mul := FieldOperation.mul

structure CallerPowerMemory (s : CPU) : Prop where
  enter : PowerEntryMemory s
  mulCode : CallerText mul.image (s.pc + 368#64) 660 s
  scratch : PointByteArea s (reservedStack s 64 - 64#64) 64
  output : PointByteArea s (s.reg 10#5) 32
  outputStack : s.reg 10#5 = s.reg 2#5
  exp : ∀ j : Fin 4, ExponentWordMemory s (s.reg 12#5 + BitVec.ofNat 64 (8 * j.val))
  link : (s.reg 1#5).toNat % 2 = 0
  inputApart : ∀ i : Fin 4, ∀ j : Fin 8,
    32 ≤ ((powerSnapshotStart s).reg 11#5 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val -
      snapshotBase (powerSnapshotStart s) 0).toNat

private theorem finalPowerPC (s : CPU) (pc : s.pc.toNat % 2 = 0) (index : s.reg 9#5 = 254#64) :
    (powerLoop s 255).pc = s.pc + 50#64 := by
  let u := powerLoop s 254
  have prior := powerLoop_control s pc index 254 (by decide)
  have even : u.pc.toNat % 2 = 0 := by rw [show u.pc = _ from prior.1]; exact pc
  let g := powerLoop_roundGeometry s pc index 254 (by decide)
  have counter : (powerSelected u).reg 9#5 = BitVec.ofNat 64 (0 : Fin 255).val := g.indexReg
  have result := exponentAdvance_effect (powerSelected u) 0 counter
  change (exponentAdvance (powerSelected u)).pc = _
  rw [result.1, if_neg (by decide : ¬ 0 < (0 : Fin 255).val),
    powerSelected_pc u g, show u.pc = _ from prior.1, BitVec.add_assoc]
  rfl

private theorem powerOutPC (s : CPU) : (execute powerOutputCode s).pc = s.pc + 24#64 := by
  change s.pc + 2#64 + 4#64 + 2#64 + 4#64 + 2#64 + 4#64 + 2#64 + 4#64 = _
  simp only [BitVec.add_assoc]
  rfl

def CallerPowerRun (scope : Crypto.Baseline.BorrowScope) (s : CPU) : Prop :=
  ∃ _ : PowerPlacement s, PointCoreABI s (powerReturned s) ∧ BorrowedPhase scope.protected s (powerReturned s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem callerPower_fromMemory {s : CPU} (memory : CallerPowerMemory s)
    {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem) :
    CallerPowerRun scope s := by
  let start := powerEntered s
  let done := powerComputed s
  let copied := powerCopied s
  let sp := reservedStack s 64
  let place := powerEntry_fromMemory memory.enter
  have first : BorrowedPhase scope.protected s start :=
    borrowedSegmentFromPermissions place (by decide +kernel) (by decide +kernel) powerEntry_decode rights
  have initialAreas : PowerRoundMemory s.pc sp (s.reg 12#5) s := by
    have left := memory.enter.frame.slice 0 32 (by decide) (by decide) (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at left
    exact ⟨memory.enter.text, memory.mulCode, memory.enter.even, memory.scratch,
      memory.enter.frame.slice 32 32 (by decide) (by decide) (by decide), left, memory.exp⟩
  have cursor := powerEntered_control s
  have init : CallerPowerStart s.pc sp (s.reg 12#5) start :=
    ⟨initialAreas.follow first, cursor.1, powerEntry_stack s, powerEntered_exponent s, cursor.2⟩
  let rounds := callerPower_loop init (rights.preserved first.permissions) 255 (by decide)
  have body : BorrowedPhase scope.protected s done := first.trans rounds.borrowed
  have finalAreas := initialAreas.follow body
  have outputAccess := powerOutputAccess_fromCallerStack s memory.enter.even memory.outputStack
  obtain ⟨target, stack⟩ := powerComputed_layout s memory.enter.even
  have even : start.pc.toNat % 2 = 0 := by rw [cursor.1]; exact forwardEven s.pc 70 memory.enter.even (by decide)
  have pc : done.pc = s.pc + 120#64 := by
    change (powerLoop start 255).pc = _
    rw [finalPowerPC start even cursor.2, show start.pc = _ from cursor.1, BitVec.add_assoc]
    rfl
  have destination : PointByteArea done (done.reg 8#5) 32 := by
    rw [show done.reg 8#5 = _ from target]
    obtain ⟨_, path⟩ := body
    exact memory.output.copy path.permissions path.keepsRead
  have source : PointByteArea done (done.reg 2#5 + 32#64) 32 := by
    rw [show done.reg 2#5 = _ from stack]
    exact finalAreas.accumulator
  let emit := powerOutput_fromMemory finalAreas.text pc finalAreas.even source destination outputAccess
  have emitted : BorrowedPhase scope.protected done copied :=
    borrowedSegmentFromPermissions emit (by decide +kernel) (by decide +kernel) powerOutput_decode
      (rights.preserved body.permissions)
  have through := body.trans emitted
  have endPC : copied.pc = s.pc + 144#64 := by
    rw [show copied.pc = _ from powerOutPC done, pc, BitVec.add_assoc]
    rfl
  have restoredStack : copied.reg 2#5 = sp :=
    (execute_keeps_register powerOutputCode done 2#5 (by decide +kernel)).trans stack
  have endText : CallerText powerInstructions s.pc 176 copied := by
    obtain ⟨_, path⟩ := emitted
    exact finalAreas.text.native path
  have saved : PointByteArea copied (copied.reg 2#5 + 64#64) 104 := by
    rw [restoredStack]
    obtain ⟨_, path⟩ := through
    exact (memory.enter.frame.slice 64 104 (by decide) (by decide) (by decide)).copy path.permissions path.keepsRead
  let finish := powerReturn_fromMemory endText endPC memory.enter.even saved
  have back := borrowedSegmentFromPermissions finish (by decide +kernel) (by decide +kernel) powerReturn_decode
    (rights.preserved through.permissions)
  let all : PowerPlacement s := ⟨place, rounds.rounds, emit, finish⟩
  have regs := powerSavedCallerReturn_fromCallerStack s memory.enter.even memory.link memory.outputStack memory.inputApart
  have abi := powerReturned_abi s (powerEntered_roundGeometry s memory.enter.even) regs
  exact ⟨all, abi, through.trans back⟩

end Crypto.Ed25519.PublicKey.RISCV64
