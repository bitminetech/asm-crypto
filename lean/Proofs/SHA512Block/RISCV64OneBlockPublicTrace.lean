import Proofs.SHA512Block.RISCV64OneBlockSail
import Proofs.SHA512Block.RISCV64BlockPublicTrace

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (Op execute PublicFlow publicPath)
open Crypto.Ed25519.PublicKey.RISCV64
  (BorrowedSailTrace borrowedSegment_matchedPublic borrowedSegment_matchedPublic_count borrowedSegment_observed scalarReturn_observedPublic observePolyCode observePolyCode_length)
open Crypto.Reference.SHA512Block (Block)

private def blockInputs : List Reg := [0, 2, 10, 11, 12]
private def saveOutputs := (publicPath (wideEnter 640) blockInputs).getD []
private def gateOutputs := (publicPath blockGate saveOutputs).getD []
private def headerOutputs := (publicPath blockSetup gateOutputs).getD []
private def tailInputs : List Reg := [0, 2, 10, 12]
private def tailOutputs := (publicPath oneBlockTail tailInputs).getD []
private def returnPrefix := (wideLeave 640).dropLast

attribute [local irreducible] blockInside

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem enterTrace_count {s t : CPU} {a b : BorrowScope}
    (ps : OneBlockPlacement s) (pt : OneBlockPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow blockInputs s t) :
    ∃ es, BorrowedSailTrace a.protected s es (blockInside s) ∧
      BorrowedSailTrace b.protected t es (blockInside t) ∧
      PublicFlow [0, 2, 10, 11, 25, 28] (blockInside s) (blockInside t) ∧ es.length ≤ 128 := by
  have saveFlow : publicPath (wideEnter 640) blockInputs = some saveOutputs := by decide +kernel
  have gateFlow : publicPath blockGate saveOutputs = some gateOutputs := by decide +kernel
  have headerFlow : publicPath blockSetup gateOutputs = some headerOutputs := by decide +kernel
  obtain ⟨_, saveS, saveT, saved, c0⟩ := borrowedSegment_matchedPublic_count ps.save pt.save rs rt
    (by decide +kernel) (by decide +kernel) blockSave_decode saveFlow same
  obtain ⟨_, gateS, gateT, gated, c1⟩ := borrowedSegment_matchedPublic_count ps.gate pt.gate
    (rs.preserved saveS.permissions) (rt.preserved saveT.permissions)
    (by decide +kernel) (by decide +kernel) blockGate_decode gateFlow saved
  have frontS := saveS.append gateS
  have frontT := saveT.append gateT
  have headerS := (blockSetup_end s).symm ▸ ps.header
  have headerT := (blockSetup_end t).symm ▸ pt.header
  obtain ⟨_, beginS, beginT, entered, c2⟩ := borrowedSegment_matchedPublic_count headerS headerT
    (rs.preserved frontS.permissions) (rt.preserved frontT.permissions)
    (by decide +kernel) (by decide +kernel) blockHeader_decode headerFlow gated
  have subset : ∀ r : Reg, r ∈ [0, 2, 10, 11, 25, 28] → r ∈ headerOutputs := by decide +kernel
  rw [blockSetup_end s] at beginS
  rw [blockSetup_end t] at beginT
  rw [blockSetup_end s, blockSetup_end t] at entered
  refine ⟨_, frontS.append beginS, frontT.append beginT, ⟨entered.pc, fun r h => entered.regs r (subset r h)⟩, ?_⟩
  simp only [List.length_append, c0, c1, c2]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem leaveTrace_count {s t : CPU} {blockS blockT : Block} {a b : BorrowScope}
    (ps : OneBlockPlacement s) (pt : OneBlockPlacement t) (is : OneBlockInput s blockS) (it : OneBlockInput t blockT)
    (rs : ScopedPermissions a (blockFinished s).mem) (rt : ScopedPermissions b (blockFinished t).mem)
    (same : PublicFlow [0, 2, 10, 11] (blockFinished s) (blockFinished t)) :
    ∃ es, BorrowedSailTrace a.protected (blockFinished s) es (runOneBlock s) ∧
      BorrowedSailTrace b.protected (blockFinished t) es (runOneBlock t) ∧ es.length ≤ 128 := by
  have tailState : PublicFlow tailInputs (blockFinished s) (blockFinished t) := by
    refine ⟨same.pc, ?_⟩
    intro r h
    by_cases ctr : r = 12#5
    · subst r
      exact (blockFinished_control s blockS is).2.2.2.trans (blockFinished_control t blockT it).2.2.2.symm
    · have sub : ∀ r : Reg, r ≠ 12#5 → r ∈ tailInputs → r ∈ [0, 2, 10, 11] := by decide +kernel
      exact same.regs r (sub r ctr h)
  have tailFlow : publicPath oneBlockTail tailInputs = some tailOutputs := by decide +kernel
  obtain ⟨_, tailS, tailT, ended, c0⟩ := borrowedSegment_matchedPublic_count ps.tail pt.tail rs rt
    (by decide +kernel) (by decide +kernel) blockTail_decode tailFlow tailState
  have shape : wideLeave 640 = returnPrefix ++ [scalar .ret 2] := by decide +kernel
  have subset : ∀ r : Reg, r ∈ [0, 2] → r ∈ tailOutputs := by decide +kernel
  have matching : observePolyCode (wideLeave 640) (blockBeforeReturn s) =
      observePolyCode (wideLeave 640) (blockBeforeReturn t) := by
    rw [shape]
    exact scalarReturn_observedPublic ⟨ended.pc, fun r h => ended.regs r (subset r h)⟩ (by decide +kernel)
  have retS := borrowedSegment_observed ps.epilogue (by decide +kernel) (by decide +kernel) blockReturn_decode
    (rs.preserved tailS.permissions)
  have retT := borrowedSegment_observed pt.epilogue (by decide +kernel) (by decide +kernel) blockReturn_decode
    (rt.preserved tailT.permissions)
  refine ⟨_, tailS.append retS, tailT.append (matching.symm ▸ retT), ?_⟩
  simp only [List.length_append, c0, observePolyCode_length]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem runOneBlock_sailTracePublic_count {s t : CPU} {blockS blockT : Block} {a b : BorrowScope}
    (is : OneBlockInput s blockS) (it : OneBlockInput t blockT) (ps : OneBlockPlacement s) (pt : OneBlockPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11, 12] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (runOneBlock s) ∧ BorrowedSailTrace b.protected t es (runOneBlock t) ∧ es.length ≤ 16640 := by
  obtain ⟨_, entryS, entryT, entered, c0⟩ := enterTrace_count ps pt rs rt same
  obtain ⟨_, bodyS, bodyT, result, c1⟩ := blockCore_sailTracePublic_count (blockInside_ready s blockS is) (blockInside_ready t blockT it)
    ps.body pt.body (rs.preserved entryS.permissions) (rt.preserved entryT.permissions) entered
  have beforeS := entryS.append bodyS
  have beforeT := entryT.append bodyT
  obtain ⟨_, endS, endT, c2⟩ := leaveTrace_count ps pt is it (rs.preserved beforeS.permissions) (rt.preserved beforeT.permissions) result
  refine ⟨_, beforeS.append endS, beforeT.append endT, ?_⟩
  simp only [List.length_append]
  omega

set_option maxRecDepth 8192 in
theorem runOneBlock_sailTracePublic {s t : CPU} {blockS blockT : Block} {a b : BorrowScope}
    (is : OneBlockInput s blockS) (it : OneBlockInput t blockT) (ps : OneBlockPlacement s) (pt : OneBlockPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11, 12] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (runOneBlock s) ∧ BorrowedSailTrace b.protected t es (runOneBlock t) := by
  obtain ⟨es, a, b, _⟩ := runOneBlock_sailTracePublic_count is it ps pt rs rt same
  exact ⟨es, a, b⟩

end Crypto.SHA512Block.RISCV64
