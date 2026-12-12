import Proofs.Ed25519Sign.RISCV64Expansion

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction memoryEvent)
open Crypto.Poly1305.RISCV64 (execute execute_append Op)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode observePolyCode_length)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment Run)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree)
open Crypto.Keccak256 (byteLength)
open Crypto.Baseline
open private stageCall move add page from Proofs.Ed25519Sign.RISCV64Stages

set_option maxRecDepth 16000

structure Cursor (base : Addr) (root now : CPU) (offset : Nat) : Prop where
  pc : now.pc = base + BitVec.ofNat 64 offset
  stack : now.reg 2#5 = root.reg 2#5 - 592#64
  message : now.reg 8#5 = root.reg 11#5
  signature : now.reg 9#5 = root.reg 12#5
  modulus : now.reg 18#5 = base + 6216#64

structure ChildEntry (stage : Stage) (base : Addr) (prior now : CPU) : Prop where
  pc : now.pc = base + BitVec.ofNat 64 (stageTarget stage)
  link : now.reg 1#5 = base + BitVec.ofNat 64 (stageSite stage + 4)
  stack : now.reg 2#5 = prior.reg 2#5
  args : arguments now = stageArguments stage prior
  holds : (now.reg 8#5, now.reg 9#5, now.reg 18#5) =
    match stage with
    | .expand => (prior.reg 11#5, prior.reg 12#5, prior.pc + 6168)
    | _ => (prior.reg 8#5, prior.reg 9#5, prior.reg 18#5)

set_option maxHeartbeats 2000000 in
theorem dispatchEffect (stage : Stage) (base : Addr) (before out : CPU)
    (pc : before.pc = base + BitVec.ofNat 64 (stageStart stage))
    (outPC : out.pc = (execute (Segment.call stage).code before).pc)
    (outRegs : out.regs = (execute (Segment.call stage).code before).regs) :
    ChildEntry stage base before out ∧ (execute (Segment.call stage).code before).mem = before.mem := by
  let ready := execute (stageSetup stage) before
  have sequence : execute (Segment.call stage).code before = (stageCall stage).step ready := by
    rw [show (Segment.call stage).code = stageSetup stage ++ [stageCall stage] from rfl, execute_append]
    rfl
  obtain ⟨args, sp, mem, setupPC⟩ := stage_arguments stage before
  have saved := stage_saved_arguments stage before
  have view (r : Crypto.RISCV64.Reg) : out.reg r = ((stageCall stage).step ready).reg r := by
    simp only [CPU.reg, outRegs, sequence]
  have atSite : ready.pc = base + BitVec.ofNat 64 (stageSite stage) := by
    rw [show ready.pc = _ from setupPC, pc, stageSite, BitVec.ofNat_add, BitVec.add_assoc]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [outPC, sequence]
    simp [stageCall, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, CPU.put, atSite]
    bv_omega
  · rw [view]
    simp (config := {decide := true}) [stageCall, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.put, CPU.reg, atSite, BitVec.ofNat_add,
      BitVec.add_assoc]
  · rw [view]
    simpa (config := {decide := true}) [stageCall, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.put, CPU.reg] using sp
  · unfold arguments
    rw [view 10, view 11, view 12, view 13]
    simpa (config := {decide := true}) [stageCall, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.put, CPU.reg] using args
  · cases stage <;> rw [view (8#5), view (9#5), view (18#5)] <;>
      simpa (config := {decide := true}) [stageCall, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.put, CPU.reg] using saved
  · rw [sequence]
    simpa only [stageCall, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.put] using mem

theorem dispatchTrace (stage : Stage) {s t : CPU} (pc : s.pc = t.pc) :
    observePolyCode (Segment.call stage).code s = observePolyCode (Segment.call stage).code t := by
  cases stage <;>
    simp (config := {decide := true}) [Segment.code, stageSetup, stageCall, move, add, page, Crypto.Poly1305.RISCV64.scalar,
      observePolyCode, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
      Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      Crypto.RISCV64.Op.accesses, CPU.advance, CPU.put, pc, Op.width, Crypto.ChaCha20.RISCV64.Op.width,
      Crypto.HMACSHA256.RISCV64.Op.width]

theorem segment_offset (stage : Stage) :
    byteLength (Segment.call stage).leading = stageStart stage := by
  cases stage <;> decide +kernel

theorem dispatch {base root current scope} (stage : Stage)
    (admit : LocalInput root current base scope)
    (pc : current.pc = base + BitVec.ofNat 64 (stageStart stage))
    (even : current.pc.toNat % 2 = 0)
    (env : Environment scope) (tick : Nat) (m : Machine) (board : ScalarBoard m) (state : StateAgrees m current) :
    ∃ next out, Run env tick m current (observePolyCode (Segment.call stage).code current) next out ∧
      StateAgrees next out ∧ SystemRegistersAgree m next ∧ ChildEntry stage base current out ∧
      (∀ e ∈ observePolyCode (Segment.call stage).code current, ∀ a ∈ e, CallAccess scope (memoryEvent a)) ∧
      (∀ r, (r = 3#5 ∨ r = 4#5) → out.reg r = current.reg r) ∧
      ∀ p, scope.protected p → out.mem.read8 p = current.mem.read8 p := by
  obtain ⟨next, out, run, agrees, system, owned, p, regs, kept⟩ := trajectory
    (seg := .call stage) admit (by rw [segment_offset]; exact pc) even
    (fun h => by cases h) (fun h => by rcases h with h | h <;> cases h)
    (fun h => by cases h) env tick m board state
  obtain ⟨abi, mem⟩ := dispatchEffect stage base current out pc p regs
  exact ⟨next, out, run, agrees, system, abi, owned, fun r h =>
    (show out.reg r = (execute (Segment.call stage).code current).reg r from by simp only [CPU.reg, regs]).trans
      (segmentPlatform (.call stage) current r h), fun q h => (kept q h).trans
        (congrArg (fun mem => mem.read8 q) mem)⟩

theorem frameSlice (root : CPU) (off n : Nat) (within : off ≤ 1952) :
    Crypto.HMACSHA256.regionSlice (rootFrame root) off n =
      ⟨root.reg 2#5 - BitVec.ofNat 64 (1952 - off), n⟩ :=
  Crypto.HMACSHA256.stackRegion_slice (root.reg 2#5) 1952 off n within

theorem evenAddress (base : Addr) (aligned : base.toNat % 8 = 0)
    (offset : Nat) (even : offset % 2 = 0) :
    (base + BitVec.ofNat 64 offset).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
  rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), even]
  omega

#print axioms dispatch

end Crypto.Ed25519.Sign.RISCV64
