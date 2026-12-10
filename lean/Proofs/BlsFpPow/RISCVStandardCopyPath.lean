import Proofs.BlsFpPow.RISCVStandardSeedPath

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute copyLoop)

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort (ChunkCodePlacement OperandMemory RAMWindow)
open Crypto.BlsFp12Conjugate.RISCV64 (source target)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.Keccak256 (byteLength)

inductive CopySite where
  | tableOne | tableBase | zeroPower | topDigit | product | output

def CopySite.offset : CopySite → Nat
  | .tableOne => 78
  | .tableBase => 104
  | .zeroPower => 206
  | .topDigit => 248
  | .product => 372
  | .output => 402

private def loadLane : Op := .core (scalar (.load .double 28 29 0) 4)
private def storeLane : Op := .core (scalar (.store .double 28 30 0) 4)

private def advanceCopy : List Op :=
  [.core (scalar (.addi 29 29 8) 2), .core (scalar (.addi 30 30 8) 2), .core (scalar (.addi 7 7 (-1#64)) 2)]

private def copyBranch : Op := .core (scalar (.branch .ne 7 0 (-14#64)) 4)

private theorem copy_partition : copyLoop = [loadLane, storeLane] ++ (advanceCopy ++ [copyBranch]) := rfl

private theorem advance_linear : ∀ op ∈ advanceCopy, FetchLinear op := by
  intro op h
  simp only [advanceCopy, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> exact ⟨⟨fun _ => rfl, by decide⟩, fun _ => rfl, fun _ => rfl⟩

private theorem branch_fetch : FetchOnly copyBranch := ⟨fun _ => rfl, by decide⟩

set_option maxRecDepth 16000 in
private theorem iteration_layout (site : CopySite) :
    (addresses copyLoop site.offset).map parse = copyLoop.map some ∧
      site.offset % 2 = 0 ∧ site.offset + 18 ≤ byteLength Crypto.BlsFpPow.Standard.riscvInstructions + 2 := by
  cases site <;> decide +kernel

private theorem word_address (p : Addr) : p + (0#64 : Addr) = p := BitVec.add_zero p

private theorem advance_pc (s : CPU) : (execute advanceCopy s).pc = s.pc + 6#64 := by
  change s.pc + 2#64 + 2#64 + 2#64 = _
  rw [BitVec.add_assoc, BitVec.add_assoc]
  rfl

private theorem advance_mem (s : CPU) : (execute advanceCopy s).mem = s.mem := rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem copy_iteration_path {base : Addr} (c : Invocation base) (site : CopySite) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) (code : Code base s)
    (place : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem)
    (load : (Access.read (source s) .double).permitted s.mem = true)
    (store : (Access.write (target s) .double).permitted s.mem = true)
    (srcRAM : RAMWindow (source s) 8) (dstRAM : RAMWindow (target s) 8) :
    Serial base s (observations copyLoop s) (execute copyLoop s) := by
  let afterLoad := loadLane.step s
  let afterStore := storeLane.step afterLoad
  let afterMoves := execute advanceCopy afterStore
  have layout := iteration_layout site
  have canFetch := fetch_permission place pc c.codeAligned layout.2.1 (by have := layout.2.2; omega : site.offset + 4 ≤ _)
  have first : OperandMemory s (loadLane.accesses s) := by
    change OperandMemory s [.fetch s.pc 4, .read (source s + 0#64) .double]
    rw [word_address]
    exact fetch_load canFetch load srcRAM
  have nextPC : afterLoad.pc = base + BitVec.ofNat 64 (site.offset + 4) := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc, BitVec.ofNat_add]
  have afterLoadMemory : afterLoad.mem = s.mem := rfl
  have afterLoadTarget : target afterLoad = target s := by
    change ((s.advance 4).put 28#5 (s.mem.read64 (source s + 0#64))).reg 30#5 = s.reg 30#5
    simp [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  have placeLoad : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base afterLoad.mem := afterLoadMemory.symm ▸ place
  have storeFetch := fetch_permission placeLoad nextPC c.codeAligned (by have := layout.2.1; omega)
    (by have := layout.2.2; omega : site.offset + 4 + 4 ≤ _)
  have second : OperandMemory afterLoad (storeLane.accesses afterLoad) := by
    change OperandMemory afterLoad [.fetch afterLoad.pc 4, .write (target afterLoad + 0#64) .double]
    rw [word_address, afterLoadTarget]
    exact fetch_store storeFetch (afterLoadMemory.symm ▸ store) dstRAM
  have storedPC : afterStore.pc = base + BitVec.ofNat 64 (site.offset + 8) := by
    change afterLoad.pc + 4#64 = _
    rw [nextPC, BitVec.add_assoc]
    change base + (BitVec.ofNat 64 (site.offset + 4) + BitVec.ofNat 64 4) = _
    rw [← BitVec.ofNat_add, Nat.add_assoc]
  have storedPlace : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base afterStore.mem := by
    refine ⟨place.window, ?_, place.packed⟩
    have perms : ∀ p, afterStore.mem.perm p = afterLoad.mem.perm p := storeLane.permissions afterLoad
    rw [Arm64.Memory.canExec, Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm perms (·.x)]
    exact placeLoad.executable
  have moveRights := fetch_linear c advanceCopy (site.offset + 8) afterStore storedPC (by have := layout.2.1; omega)
    (by change site.offset + 8 + 6 ≤ _; have := layout.2.2; omega) storedPlace advance_linear
  have branchPC : afterMoves.pc = base + BitVec.ofNat 64 (site.offset + 14) := by
    rw [advance_pc, storedPC, BitVec.add_assoc]
    change base + (BitVec.ofNat 64 (site.offset + 8) + BitVec.ofNat 64 6) = _
    rw [← BitVec.ofNat_add, Nat.add_assoc]
  have branchPlace : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base afterMoves.mem := (advance_mem afterStore).symm ▸ storedPlace
  have branchRights := fetch_one c branchPC (by have := layout.2.1; omega)
    (by change site.offset + 14 + 4 ≤ _; have := layout.2.2; omega) branchPlace branch_fetch
  have tail : operandsAllowed base (advanceCopy ++ [copyBranch]) (site.offset + 8) afterStore :=
    operands_append base advanceCopy [copyBranch] (site.offset + 8) afterStore ⟨moveRights, branchPC, branchRights, trivial⟩
  have rights : operandsAllowed base copyLoop site.offset s := by
    rw [copy_partition]
    exact ⟨pc, first, nextPC, second, tail⟩
  exact checked_fragment layout.1 code place rights

end Crypto.BlsFpPow.RISCV64.Standard
