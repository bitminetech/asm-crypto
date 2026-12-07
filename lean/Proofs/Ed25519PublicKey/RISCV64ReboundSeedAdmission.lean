import Proofs.Ed25519PublicKey.RISCV64ReboundRootPhase

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (Addr CPU Access MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Baseline (Authority BorrowScope)
open Crypto.SHA512Blocks.RISCV64.Caller (Invocation CallerEntry callMemory logicalState)
open Crypto.SHA512Blocks.RISCV64.Caller.Seed (descriptor)

private def serialMemory (scope : BorrowScope) : MemorySchedule scope.protected :=
  ⟨fun _ s => s.mem, fun _ _ _ _ => rfl⟩

private theorem registersOfBorrow {p : Addr → Prop} {s actual : CPU} {m : Machine}
    (agrees : RegistersAgree m actual) (kept : BorrowAgreement p s actual) : RegistersAgree m s := by
  constructor
  · exact agrees.pc.trans (congrArg some kept.pc.symm)
  · intro r
    exact (agrees.gprs r).trans (congrArg some (congrArg
      (fun regs => (CPU.mk s.pc regs s.mem).reg r) kept.registers.symm))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem reboundSeed_fromSailPrefix {root entry : CPU} {scope : BorrowScope}
    {events : List (List Access)} {base : Addr} {seed : Vector UInt8 32} {auth : Authority}
    (ran : BorrowedSailTrace scope.protected root events entry)
    (machine : Machine) (platform : ScalarBoard machine) (loaded : StateAgrees machine root)
    (caller : CallerEntry base entry (descriptor seed) 56 auth)
    (ram : ∀ p, (callMemory base entry 56).scope.protected p → RAMWindow p 1)
    (image : RAMWindow base 3032)
    (allowed : PhysicalGrants ((logicalState (callMemory base entry 56) (descriptor seed) entry).mem) entry.mem)
    (included : ∀ p, (callMemory base entry 56).scope.protected p → scope.protected p) :
    Nonempty (ReboundSeedCall base entry seed scope) := by
  obtain ⟨next, actual, _, agrees, kept, stable⟩ :=
    ran.schedule (serialMemory scope) 0 root (BorrowAgreement.refl _ _) machine platform loaded
  have board : ScalarBoard next := platform.of_system stable
  have registers : RegistersAgree next entry := registersOfBorrow agrees.regs kept
  let mem := (logicalState (callMemory base entry 56) (descriptor seed) entry).mem
  have view : StateAgrees (resumeRAM next mem) (logicalState (callMemory base entry 56) (descriptor seed) entry) :=
    resumeRAM_registers next entry mem registers
  let admitted : Invocation base :=
    ⟨entry, descriptor seed, 56, auth, caller, resumeRAM next mem, board.replaceRAM (resumeRAM next mem).mem, view, ram, image⟩
  exact ⟨⟨admitted, rfl, rfl, allowed, included⟩⟩

end Crypto.Ed25519.PublicKey.RISCV64
