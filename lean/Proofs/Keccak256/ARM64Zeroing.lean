import Proofs.Keccak256.ARM64RoundBody

namespace Crypto.Keccak256.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite)

def zeroPair (slot : Nat) : Arm64.Instr :=
  .stp .W64 .xzr .xzr (.Offset .sp (BitVec.ofNat 64 (8 * slot)))

def zeroSingle (slot : Nat) : Arm64.Instr :=
  .str .X64 .xzr (.Offset .sp (BitVec.ofNat 64 (8 * slot)))

def zeroPairs (start : Nat) : Nat → List Arm64.Instr
  | 0 => []
  | n + 1 => zeroPairs start n ++ [zeroPair (start + 2 * n)]

def zeroStateCode : List Arm64.Instr := zeroPairs 0 12 ++ [zeroSingle 24]
def zeroTailCode : List Arm64.Instr := zeroPairs 25 8 ++ [zeroSingle 41]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem zeroState_decoded :
    ((List.range 13).map fun i => decodeAt (0x14 + 4 * i)) = zeroStateCode.map some := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem zeroTail_decoded :
    ((List.range 9).map fun i => decodeAt (0x50 + 4 * i)) = zeroTailCode.map some := by decide +kernel

private theorem zero_pair_effect (cpu : Arm64.State) (slot : Nat) (access : RoundAccess cpu)
    (inside : slot + 1 < 50) :
    Arm64.execInstWithSvc Arm64.noSyscalls (zeroPair slot) cpu = (cpu.setMem
      ((cpu.mem.write64 (wordAddress cpu.sp slot) 0#64).write64
        (wordAddress cpu.sp (slot + 1)) 0#64)).advancePC := by
  have writable := access.writable slot (by omega)
  have following := access.writable (slot + 1) inside
  have adjacent : wordAddress cpu.sp slot + 8#64 = wordAddress cpu.sp (slot + 1) := by
    simp [wordAddress, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
  simp only [zeroPair, Arm64.execInstWithSvc, Arm64.execStp, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
    Arm64.checkRegSPAligned, access.aligned, Arm64.evalAddrMode, read_sp, read_zero]
  change (if !(cpu.mem.canWrite (wordAddress cpu.sp slot) 8 &&
      cpu.mem.canWrite (wordAddress cpu.sp slot + 8#64) 8)
    then cpu.setStatus (.Exception "permission fault") else _) = _
  simp [adjacent, writable, following, Arm64.State.readReg, Arm64.Memory.writeSized]
  erw [adjacent]
  rfl

private theorem zero_single_effect (cpu : Arm64.State) (slot : Nat) (access : RoundAccess cpu)
    (inside : slot < 50) :
    Arm64.execInstWithSvc Arm64.noSyscalls (zeroSingle slot) cpu =
      (cpu.setMem (cpu.mem.write64 (wordAddress cpu.sp slot) 0#64)).advancePC := by
  have writable := access.writable slot inside
  unfold wordAddress at writable
  simp [zeroSingle, Arm64.execInstWithSvc, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
    Arm64.checkRegSPAligned, access.aligned, Arm64.evalAddrMode, Arm64.Memory.writeSized,
    wordAddress, writable, Arm64.State.readReg]

private theorem access_advance (cpu : Arm64.State) (m : Arm64.Memory) (advance : Nat)
    (access : RoundAccess cpu)
    (read : ∀ p n, cpu.mem.canRead p n = true → m.canRead p n = true)
    (write : ∀ p n, m.canWrite p n = cpu.mem.canWrite p n) :
    RoundAccess ((cpu.setMem m).setPC (cpu.pc + BitVec.ofNat 64 advance)) := by
  exact ⟨access.aligned, fun n bound => read _ _ (access.readable n bound),
    fun n bound => (write _ _).trans (access.writable n bound)⟩

private theorem wordAddress_add (base : Address) (start i : Nat) :
    wordAddress (wordAddress base start) i = wordAddress base (start + i) := by
  simp only [wordAddress, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

set_option maxRecDepth 4096 in
theorem zero_pairs_effect (cpu : Arm64.State) (access : RoundAccess cpu) (start n : Nat)
    (inside : start + 2 * n ≤ 50) :
    runRoundCode (zeroPairs start n) cpu =
      (cpu.setMem (writeWords cpu.mem (wordAddress cpu.sp start) (fun _ => 0#64) (2 * n))).setPC
        (cpu.pc + BitVec.ofNat 64 (4 * n)) := by
  induction n with
  | zero => cases cpu; simp [runRoundCode, zeroPairs, writeWords, Arm64.State.setMem, Arm64.State.setPC]
  | succ n ih =>
    have previous := ih (by omega)
    let cleared := writeWords cpu.mem (wordAddress cpu.sp start) (fun _ => 0#64) (2 * n)
    let mid := (cpu.setMem cleared).setPC (cpu.pc + BitVec.ofNat 64 (4 * n))
    have ready : RoundAccess mid := access_advance cpu cleared (4 * n) access
      (fun p n granted => writeWords_canRead _ _ _ _ p n granted)
      (fun p n => writeWords_canWrite _ _ _ _ p n)
    have one := zero_pair_effect mid (start + 2 * n) ready (by omega)
    have followed : runRoundCode (zeroPairs start (n + 1)) cpu =
        Arm64.execInstWithSvc Arm64.noSyscalls (zeroPair (start + 2 * n)) mid := by
      simp only [zeroPairs, runRoundCode, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change Arm64.execInstWithSvc Arm64.noSyscalls _ (runRoundCode (zeroPairs start n) cpu) = _
      rw [previous]
    rw [followed, one]
    have index : start + 2 * n + 1 = start + (2 * n + 1) := by omega
    have increment : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    have extended : writeWords cpu.mem (wordAddress cpu.sp start) (fun _ => 0#64) (2 * (n + 1)) =
        (cleared.write64 (wordAddress cpu.sp (start + 2 * n)) 0#64).write64
          (wordAddress cpu.sp (start + 2 * n + 1)) 0#64 := by
      rw [increment]
      change (cleared.write64 (wordAddress (wordAddress cpu.sp start) (2*n)) 0#64).write64
        (wordAddress (wordAddress cpu.sp start) (2*n + 1)) 0#64 = _
      rw [wordAddress_add, wordAddress_add, index]
    rw [extended]
    cases cpu
    simp [mid, cleared, Arm64.State.setMem, Arm64.State.setPC, Arm64.State.advancePC,
      Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

set_option maxRecDepth 4096 in
theorem zero_region_effect (cpu : Arm64.State) (access : RoundAccess cpu) (start n : Nat)
    (inside : start + 2 * n < 50) :
    runRoundCode (zeroPairs start n ++ [zeroSingle (start + 2 * n)]) cpu =
      (cpu.setMem (writeWords cpu.mem (wordAddress cpu.sp start) (fun _ => 0#64) (2 * n + 1))).setPC
        (cpu.pc + BitVec.ofNat 64 (4 * (n + 1))) := by
  have paired := zero_pairs_effect cpu access start n (by omega)
  let memory := writeWords cpu.mem (wordAddress cpu.sp start) (fun _ => 0#64) (2 * n)
  let mid := (cpu.setMem memory).setPC (cpu.pc + BitVec.ofNat 64 (4 * n))
  have ready : RoundAccess mid := access_advance cpu memory (4 * n) access
    (fun p n h => writeWords_canRead _ _ _ _ p n h) (fun p n => writeWords_canWrite _ _ _ _ p n)
  have final := zero_single_effect mid (start + 2 * n) ready inside
  change (zeroPairs start n ++ [zeroSingle (start + 2 * n)]).foldl _ cpu = _
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  change Arm64.execInstWithSvc Arm64.noSyscalls _ (runRoundCode (zeroPairs start n) cpu) = _
  rw [paired, final]
  cases cpu
  simp [mid, memory, Arm64.State.setMem, Arm64.State.setPC, Arm64.State.advancePC,
    Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc, wordAddress, writeWords, Nat.mul_add]

end Crypto.Keccak256.ARM64
