import Proofs.SHA512OneShot.RISCV64UpdateBlocks
import Proofs.SHA512OneShot.RISCV64DynamicSailDecode
import Proofs.SHA512Block.RISCV64SeedUpdateSail

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (execute PublicFlow publicPath)
open Crypto.Reference.SHA512Block (Block)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count borrowedSegment_observed
  observePolyCode observePolyCode_length)

private def prefixRegs : List Reg := [0, 2, 8, 9, 18]
private def gateRegs : List Reg := [0, 2, 8, 9, 12, 18]
private def callRegs := (publicPath updateFullCall gateRegs).getD []

structure UpdateBlocksPlacement (n : Nat) (s : CPU) where
  gate : SegmentAccess seedUpdateCheckBlocksImage seedUpdateCheckBlocks s (fullGate s)
  call : n ≠ 0 → SegmentAccess updateFullCallImage updateFullCall (fullGate s) (fullCall s)
  compress : n ≠ 0 → CompressorPlacement n (fullCall s)

set_option maxRecDepth 8192 in
theorem updateBlocks_sailTracePublic {s t : CPU} {a b : BorrowScope} (left right : List Block)
    (lengths : left.length = right.length)
    (ps : UpdateBlocksPlacement left.length s) (pt : UpdateBlocksPlacement right.length t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem) (same : PublicFlow prefixRegs s t)
    (is : left ≠ [] → CompressorInput (fullCall s) left) (it : right ≠ [] → CompressorInput (fullCall t) right)
    (countS : s.reg 18#5 >>> 7 = BitVec.ofNat 64 left.length)
    (countT : t.reg 18#5 >>> 7 = BitVec.ofNat 64 right.length) :
    ∃ events, BorrowedSailTrace a.protected s events (runUpdateBlocks left.length s) ∧
      BorrowedSailTrace b.protected t events (runUpdateBlocks right.length t) ∧
      PublicFlow prefixRegs (runUpdateBlocks left.length s) (runUpdateBlocks right.length t) ∧
      events.length ≤ 16400 * left.length + 72 := by
  have observed : observePolyCode seedUpdateCheckBlocks s = observePolyCode seedUpdateCheckBlocks t := by
    change [[Access.fetch s.pc 4], [.fetch (s.pc + 4#64) 2]] = [[Access.fetch t.pc 4], [.fetch (t.pc + 4#64) 2]]
    rw [same.pc]
  have gateS := borrowedSegment_observed ps.gate (by decide +kernel) (by decide +kernel) checkBlocks_decode rs
  have gateT := observed.symm ▸ (borrowedSegment_observed pt.gate (by decide +kernel) (by decide +kernel) checkBlocks_decode rt)
  have afterS := fullBlockGate_effect s
  have afterT := fullBlockGate_effect t
  have blocksEqual : s.reg 18#5 >>> 7 = t.reg 18#5 >>> 7 := by rw [countS, countT, lengths]
  have sameGate : PublicFlow gateRegs (fullGate s) (fullGate t) := by
    refine ⟨?_, ?_⟩
    · rw [show (fullGate s).pc = _ from afterS.cursor, show (fullGate t).pc = _ from afterT.cursor, same.pc, blocksEqual]
    · intro r appears
      simp only [gateRegs, List.mem_cons, List.not_mem_nil, or_false] at appears
      rcases appears with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
      · exact afterS.stack.trans ((same.regs 2#5 (by decide)).trans afterT.stack.symm)
      · exact afterS.context.trans ((same.regs 8#5 (by decide)).trans afterT.context.symm)
      · exact afterS.source.trans ((same.regs 9#5 (by decide)).trans afterT.source.symm)
      · exact afterS.count.trans (blocksEqual.trans afterT.count.symm)
      · exact afterS.length.trans ((same.regs 18#5 (by decide)).trans afterT.length.symm)
  have bound : seedUpdateCheckBlocks.length ≤ 3 := by decide +kernel
  have resultS := runUpdateBlocks_control s left countS is
  have resultT := runUpdateBlocks_control t right countT it
  have joined : PublicFlow prefixRegs (runUpdateBlocks left.length s) (runUpdateBlocks right.length t) := by
    refine ⟨resultS.resume.trans ((congrArg (· + 20#64) same.pc).trans resultT.resume.symm), ?_⟩
    intro r membership
    simp only [prefixRegs, List.mem_cons, List.not_mem_nil, or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact resultS.stack.trans ((same.regs 2#5 (by decide)).trans resultT.stack.symm)
    · exact resultS.context.trans ((same.regs 8#5 (by decide)).trans resultT.context.symm)
    · exact resultS.stream.trans ((congrArg (· + BitVec.ofNat 64 (128 * left.length)) (same.regs 9#5 (by decide))).trans
        ((congrArg (fun n => t.reg 9#5 + BitVec.ofNat 64 (128 * n)) lengths).trans resultT.stream.symm))
    · exact resultS.length.trans ((same.regs 18#5 (by decide)).trans resultT.length.symm)
  by_cases noBlocks : left.length = 0
  · have noneT := lengths.symm.trans noBlocks
    have finishS : runUpdateBlocks left.length s = fullGate s := if_pos noBlocks
    have finishT : runUpdateBlocks right.length t = fullGate t := if_pos noneT
    refine ⟨observePolyCode seedUpdateCheckBlocks s, ?_, ?_, joined, ?_⟩
    · rw [finishS]
      exact gateS
    · rw [finishT]
      exact gateT
    · rw [observePolyCode_length]
      omega
  · have hasBlocksT : right.length ≠ 0 := lengths ▸ noBlocks
    have flowingCall : publicPath updateFullCall gateRegs = some callRegs := by decide +kernel
    obtain ⟨_, enteredS, enteredT, shared, callCount⟩ := borrowedSegment_matchedPublic_count (ps.call noBlocks) (pt.call hasBlocksT)
      (rs.preserved gateS.permissions) (rt.preserved gateT.permissions)
      (by decide +kernel) (by decide +kernel) updateFullCall_sailDecode flowingCall sameGate
    have as_ := gateS.append enteredS
    have at_ := gateT.append enteredT
    have leftInput := is (fun nil => noBlocks (by simp [nil]))
    have rightInput := it (fun nil => hasBlocksT (by simp [nil]))
    have readyS := compressorOperands _ _ leftInput
    have readyT := compressorOperands _ _ rightInput
    have span : ∀ r : Reg, r ∈ [0, 2, 10, 11, 12] → r ∈ callRegs := by decide +kernel
    have entry : PublicFlow [0, 2, 10, 11, 12] (fullCall s) (fullCall t) :=
      ⟨shared.pc, fun r h => shared.regs r (span r h)⟩
    obtain ⟨_, ranS, ranT, c1⟩ := runCompressor_sailTracePublic left right lengths (ps.compress noBlocks) (pt.compress hasBlocksT)
      (deriveLoopInputs _ _ readyS leftInput.fit) (deriveLoopInputs _ _ readyT rightInput.fit)
      (rs.preserved as_.permissions) (rt.preserved at_.permissions) entry
    have finishS : runUpdateBlocks left.length s = runCompressor left.length (fullCall s) := if_neg noBlocks
    have finishT : runUpdateBlocks right.length t = runCompressor right.length (fullCall t) := if_neg hasBlocksT
    refine ⟨_, finishS.symm ▸ as_.append ranS, finishT.symm ▸ at_.append ranT, joined, ?_⟩
    simp only [List.length_append, observePolyCode_length, callCount]
    have exactCall : updateFullCall.length = 5 := by decide +kernel
    omega

end Crypto.SHA512OneShot.RISCV64
