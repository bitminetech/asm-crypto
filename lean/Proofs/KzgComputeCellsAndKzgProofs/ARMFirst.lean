import Proofs.KzgComputeCellsAndKzgProofs.ARMInitial
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection InstructionObservation SameCellsOn
  observedAccessEvent projection_read64 caller_region_contains_offset caller_region_write)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_scope restricted_read64)
open Crypto.BlsFp12Mul.ARM64 (view code_view restrict_byte_write restore_linked_path)
open Crypto.HMACSHA256.ARM64 (savedRegister decodedEvents)

open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.HMACSHA256.ARM64 (frameEnterEvents saveCode save_code_events decodedEvents_append enter_code enteredState)
open Crypto.X25519.Mul.ARM64 (mov movz)


open Crypto.ARM64.Imported (instructionObservation runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.ChaCha20.ARM64 (execute)

theorem first_path {base : Word} {s : State} (pc : s.pc = base)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) (save : SaveGrants s)
    (read : (Crypto.HMACSHA256.ARM64.frameMem s 96).canRead (s.readReg64 .x2) 8 = true) :
    LinkedExecution (imageAt base) s (decodedEvents (enterCode ++ [capacityBranch]) s)
      (runDecoded (enterCode ++ [capacityBranch]) s) := by
  have before : runDecoded enterCode s = execute compareSize (captured s) := by
    change runDecoded (beforeLoad ++ [loadSize, compareSize]) s = _
    rw [run_append,before_effect _ save]
    change execute compareSize (execute loadSize (saved s)) = _
    rw [load_size _ (by exact read)]
    rfl
  have alive : (runDecoded enterCode s).status = .Running := by rw [before]; exact live
  have head := straight enter_checked (base := base) (s := s) (by simpa using pc) loaded alive
  have site : (runDecoded enterCode s).pc = base + BitVec.ofNat 64 64 := by
    rw [before]
    change s.pc + 56#64 + 4#64 + 4#64 = _
    rw [pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have next : (execute capacityBranch (runDecoded enterCode s)).status = .Running := by
    rw [before,capacity_effect]
    exact live
  have tail := jump capacity_decoded (.localStep (by decide)) site (by decide) (head.keeps_code loaded) alive next
  rw [decodedEvents_append,run_append]
  exact head.append tail

theorem Invocation.first {base : Word} {s : State} {n : Nat} (c : Invocation rom base s n) :
    LinkedExecution (imageAt base) s (decodedEvents (enterCode ++ [capacityBranch]) s)
      (runDecoded (enterCode ++ [capacityBranch]) s) :=
  first_path c.pc c.image.wrapper c.live c.saves c.read_size

end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
