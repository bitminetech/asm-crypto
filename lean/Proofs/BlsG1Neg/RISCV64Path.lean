import Proofs.BlsG1Neg.RISCV64Returned

namespace Crypto.BlsG1Neg.RISCV64

open Crypto.RISCV64 (Addr CPU Access InRegion)
open Crypto.Poly1305.RISCV64
  (CodeGrants DataGrants LeafGrants Replay execute fragment_replay loaded)
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsG1Neg.ARM64 (coordinate coordinateRegion coordinate_valid)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead)

def complete (s : CPU) : CPU := execute afterCall (afterFp s)

structure Executed {base : Addr} (c : Invocation base)
    (early a b d late : List (List Access)) : Prop where
  path : Path base c.cpu (called c.cpu) (afterFp c.cpu) (complete c.cpu) (wrapperPrefix ++ [call])
    early ((a ++ b) ++ d) late
  callee : Crypto.BlsFpNeg.RISCV64.Path (calleeBase base) (called c.cpu) a b d

private theorem coordinate_alignment (p : Addr) (aligned : p.toNat % 8 = 0) :
    (coordinate p 1).toNat % 8 = 0 :=
  InRegion.aligned (width := .double) (size := 144) ⟨48, by decide, by decide, rfl⟩ aligned

private theorem call_grants (s : CPU) : DataGrants [call] s := ⟨rfl, True.intro⟩

theorem callee_grants {base : Addr} (c : Invocation base) (ready : Ready c)
    (code : CodeGrants fpCode (calleeBase base) (called c.cpu)) :
    LeafGrants Crypto.BlsFpNeg.RISCV64.leaf (calleeBase base) (called c.cpu) := by
  refine ⟨code.align, code.executable, ?_, ?_, ?_, ?_⟩
  · change (called c.cpu).mem.canRead ((called c.cpu).reg 11#5) 48 = true
    rw [ready.source, ready.memory, c.memory_prepared, writeCoordinate, writeCoordinate, frameMemory]
    exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _
      (writeWords_canRead _ _ _ _ _ _ (c.coordinate_read 1)))
  · change ((called c.cpu).reg 11#5).toNat % 8 = 0
    rw [ready.source]
    exact coordinate_alignment _ c.inputAligned
  · change ((called c.cpu).reg 10#5).toNat % 8 = 0
    rw [ready.destination]
    exact coordinate_alignment _ c.outputAligned
  · change (called c.cpu).mem.canWrite ((called c.cpu).reg 10#5) 48 = true
    rw [ready.destination, ready.memory, c.memory_prepared, writeCoordinate, writeCoordinate, frameMemory]
    simpa using c.coordinate_write 1

theorem pool_readable {base : Addr} (c : Invocation base) (ready : Ready c) :
    (called c.cpu).mem.canRead (calleeBase base + BitVec.ofNat 64 Crypto.BlsFpNeg.riscvModulusOffset) 48 = true := by
  have pool : c.cpu.mem.canRead (poolRegion base).base 48 = true := by
    simpa only [BitVec.add_zero] using caller_region_read _ _ c.poolExtent
      (fun p h => c.readable p (.inr (.inr h))) 0 48 (show 0 + 48 ≤ 48 by decide)
  rw [ready.memory, c.memory_prepared, writeCoordinate, writeCoordinate, frameMemory]
  exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ pool))

theorem pool_aligned {base : Addr} (c : Invocation base) :
    (calleeBase base + BitVec.ofNat 64 Crypto.BlsFpNeg.riscvModulusOffset).toNat % 8 = 0 := by
  have offset : (BitVec.ofNat 64 Crypto.BlsFpNeg.riscvModulusOffset).toNat % 8 = 0 := by decide +kernel
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod, c.callee_aligned, offset]

set_option maxRecDepth 8192 in
theorem native_path {base : Addr} (c : Invocation base) (ready : Ready c) (returned : Returned c)
    (finishData : DataGrants afterCall (afterFp c.cpu)) :
    ∃ early a b d late, Executed c early a b d late := by
  obtain ⟨a, writes⟩ := prefix_replay c.cpu c.pc c.wrapperLoaded c.code_grants (invocation_grants c)
  obtain ⟨image, granted⟩ := writes.keeps_code c.wrapperLoaded c.code_grants
  have atCall : (prepared c.cpu).pc = base + BitVec.ofNat 64 riscvCallOffset := by
    rw [prepared_pc, c.pc]
    rfl
  obtain ⟨edge, jump⟩ := fragment_replay call_checked atCall image granted (call_grants _)
  have edgePath : Replay riscvInstructions base (prepared c.cpu) [call] edge (called c.cpu) := jump
  have entered := writes.append edgePath
  obtain ⟨calleeLoaded, calleeCode⟩ := replay_keeps_code entered c.calleeLoaded c.callee_code_grants
  obtain ⟨wrapperLoaded, wrapperCode⟩ := entered.keeps_code c.wrapperLoaded c.code_grants
  obtain ⟨b, d, e, callee⟩ := Crypto.BlsFpNeg.RISCV64.path _ ready.pc calleeLoaded
    (callee_grants c ready calleeCode) (pool_readable c ready) (pool_aligned c)
  obtain ⟨resumed, resumedCode⟩ := replay_keeps_code callee.full wrapperLoaded wrapperCode
  obtain ⟨last, finished⟩ := fragment_replay return_checked returned.pc resumed resumedCode finishData
  exact ⟨a ++ edge, b, d, e, last, ⟨⟨entered, callee.full, finished⟩, callee⟩⟩

end Crypto.BlsG1Neg.RISCV64
