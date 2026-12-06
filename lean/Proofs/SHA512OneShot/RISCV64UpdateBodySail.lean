import Proofs.SHA512OneShot.RISCV64UpdateBlocksSail
import Proofs.SHA512OneShot.RISCV64TailCopySail
import Proofs.SHA512OneShot.RISCV64MessageInput
import Proofs.SHA512OneShot.RISCV64UpdateData

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Access Reg)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (execute PublicFlow publicPath public_path)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Digest (messageBlocks tailCount)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_observed
  borrowedSegment_matchedPublic_count observePolyCode observePolyCode_length observePoly_eq observeAppend)

private def initialPrefix := seedUpdateInitial.dropLast
private def beforeInitial : List Reg := [0, 2, 10, 11]
private def beforeCopy : List Reg := [0, 2, 8, 9, 18]
private def afterSetup := (publicPath seedUpdateCopySetup beforeCopy).getD []

private theorem initial_observed {s t : CPU} (same : PublicFlow beforeInitial s t) :
    observePolyCode seedUpdateInitial s = observePolyCode seedUpdateInitial t := by
  have shape : seedUpdateInitial = initialPrefix ++ [scalar (.branch .eq 19 0 70#64) 4] := by decide +kernel
  have checked : (publicPath initialPrefix beforeInitial).isSome = true := by decide +kernel
  obtain ⟨_, flow⟩ := Option.isSome_iff_exists.mp checked
  obtain ⟨events, state⟩ := public_path flow same
  have earlier := (observePoly_eq initialPrefix s).trans (events.trans (observePoly_eq initialPrefix t).symm)
  have later (u : CPU) : observePolyCode [scalar (.branch .eq 19 0 70#64) 4] u = [[Access.fetch u.pc 4]] := rfl
  rw [shape, observeAppend, observeAppend, earlier, later, later, state.pc]

def enteredBody (s : CPU) (b : ByteList) :=
  copyEnd (seedUpdateBeforeBlocks s) (messageBlocks b.bytes.data).length (b.bytes.size % 128)

structure UpdateBodyPlacement (s : CPU) (message : ByteList) where
  initial : SegmentAccess seedUpdateInitialImage seedUpdateInitial s (seedUpdateBeforeBlocks s)
  blocks : UpdateBlocksPlacement (messageBlocks message.bytes.data).length (seedUpdateBeforeBlocks s)
  setup : SegmentAccess seedUpdateCopySetupImage seedUpdateCopySetup
    (runUpdateBlocks (messageBlocks message.bytes.data).length (seedUpdateBeforeBlocks s))
    (copySetup (seedUpdateBeforeBlocks s) (messageBlocks message.bytes.data).length)
  copying : TailCopyPlacement (copySetup (seedUpdateBeforeBlocks s) (messageBlocks message.bytes.data).length)
    (message.bytes.size % 128)

structure UpdateTraceInput (s : CPU) (message : ByteList) : Prop where
  countFits : message.bytes.size < 2^64
  empty : s.mem.read64 (s.reg 10#5 + 64#64) = 0#64
  count : s.mem.read64 (s.reg 11#5 + 16#64) = BitVec.ofNat 64 message.bytes.size
  compressor : messageBlocks message.bytes.data ≠ [] →
    CompressorInput (fullCall (seedUpdateBeforeBlocks s)) (messageBlocks message.bytes.data)

private theorem initial_public {s t : CPU} {l r : ByteList} (same : PublicFlow beforeInitial s t)
    (sizes : l.bytes.size = r.bytes.size) (input : seedUpdateInput s = seedUpdateInput t)
    (a : UpdateTraceInput s l) (b : UpdateTraceInput t r) :
    PublicFlow beforeCopy (seedUpdateBeforeBlocks s) (seedUpdateBeforeBlocks t) := by
  have x := emptyUpdate_effect s _ a.empty a.count
  have y := emptyUpdate_effect t _ b.empty b.count
  refine ⟨x.cursor.trans ((congrArg (· + 98#64) same.pc).trans y.cursor.symm), ?_⟩
  intro g member
  simp only [beforeCopy, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact x.stack.trans ((same.regs 2#5 (by decide)).trans y.stack.symm)
  · exact x.context.trans ((same.regs 10#5 (by decide)).trans y.context.symm)
  · exact x.source.trans (input.trans y.source.symm)
  · exact x.bytes.trans ((congrArg (BitVec.ofNat 64) sizes).trans y.bytes.symm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem updateBody_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (l r : ByteList) (sizes : l.bytes.size = r.bytes.size)
    (ps : UpdateBodyPlacement s l) (pt : UpdateBodyPlacement t r)
    (is : UpdateTraceInput s l) (it : UpdateTraceInput t r)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow beforeInitial s t) (source : seedUpdateInput s = seedUpdateInput t) :
    ∃ es, BorrowedSailTrace a.protected s es (enteredBody s l) ∧
      BorrowedSailTrace b.protected t es (enteredBody t r) ∧
      es.length ≤ 16400 * (messageBlocks l.bytes.data).length + (l.bytes.size % 128) * 32 + 160 := by
  let left := messageBlocks l.bytes.data
  let right := messageBlocks r.bytes.data
  let n := l.bytes.size % 128
  have tails : r.bytes.size % 128 = n := congrArg (· % 128) sizes.symm
  have counts : left.length = right.length := by
    simp only [left, right, Crypto.Reference.SHA512Digest.messageBlocks_length]
    exact congrArg (· / 128) sizes
  have stageS := emptyUpdate_effect s _ is.empty is.count
  have stageT := emptyUpdate_effect t _ it.empty it.count
  have nS : (seedUpdateBeforeBlocks s).reg 18#5 >>> 7 = BitVec.ofNat 64 left.length :=
    (congrArg (fun n : BitVec 64 => n >>> 7) stageS.bytes).trans (fullBlocks l is.countFits)
  have nT : (seedUpdateBeforeBlocks t).reg 18#5 >>> 7 = BitVec.ofNat 64 right.length :=
    (congrArg (fun n : BitVec 64 => n >>> 7) stageT.bytes).trans (fullBlocks r it.countFits)
  have initialS := borrowedSegment_observed ps.initial (by decide +kernel) (by decide +kernel) initial_decode rs
  have initialT := borrowedSegment_observed pt.initial (by decide +kernel) (by decide +kernel) initial_decode rt
  have beginT := (initial_observed same).symm ▸ initialT
  obtain ⟨_, blocksS, blocksT, flow, blockCount⟩ := updateBlocks_sailTracePublic left right counts ps.blocks pt.blocks
    (rs.preserved initialS.permissions) (rt.preserved beginT.permissions) (initial_public same sizes source is it)
    is.compressor it.compressor nS nT
  have prefixS := initialS.append blocksS
  have prefixT := beginT.append blocksT
  have setupFlow : publicPath seedUpdateCopySetup beforeCopy = some afterSetup := by decide +kernel
  obtain ⟨_, prepS, prepT, app, prepCount⟩ := borrowedSegment_matchedPublic_count ps.setup pt.setup
    (rs.preserved prefixS.permissions) (rt.preserved prefixT.permissions)
    (by decide +kernel) (by decide +kernel) copySetup_decode setupFlow flow
  have dataS := runUpdateBlocks_control (seedUpdateBeforeBlocks s) left nS is.compressor
  have dataT := runUpdateBlocks_control (seedUpdateBeforeBlocks t) right nT it.compressor
  have controlS := tailCopySetup_effect (runUpdateBlocks left.length (seedUpdateBeforeBlocks s))
  have controlT := tailCopySetup_effect (runUpdateBlocks right.length (seedUpdateBeforeBlocks t))
  have computed : (copySetup (seedUpdateBeforeBlocks s) left.length).reg 6#5 =
      (copySetup (seedUpdateBeforeBlocks t) right.length).reg 6#5 :=
    controlS.bytes.trans ((congrArg (· &&& 127#64)
      (dataS.length.trans (stageS.bytes.trans ((congrArg (BitVec.ofNat 64) sizes).trans
        (dataT.length.trans stageT.bytes).symm)))).trans controlT.bytes.symm)
  have copies : PublicFlow [0, 2, 6, 7, 9]
      (copySetup (seedUpdateBeforeBlocks s) left.length) (copySetup (seedUpdateBeforeBlocks t) right.length) := by
    refine ⟨app.pc, ?_⟩
    intro g member
    by_cases counter : g = 6#5
    · subst g; exact computed
    · have rest : ∀ g : Reg, g ≠ 6#5 → g ∈ [0, 2, 6, 7, 9] → g ∈ afterSetup := by decide +kernel
      exact app.regs g (rest g counter member)
  have copyT : TailCopyPlacement (copySetup (seedUpdateBeforeBlocks t) right.length) n := by
    have h := pt.copying
    rw [tails] at h
    exact h
  have enteredS := prefixS.append prepS
  have enteredT := prefixT.append prepT
  obtain ⟨_, tailS, tailT, tailLen⟩ := tailCopy_sailTracePublic n ps.copying copyT
    (rs.preserved enteredS.permissions) (rt.preserved enteredT.permissions) copies
  have outS : enteredBody s l = seedCopyAfterGuard (runSeedCopy (copySetup (seedUpdateBeforeBlocks s) left.length) n) := rfl
  have outT : enteredBody t r = seedCopyAfterGuard (runSeedCopy (copySetup (seedUpdateBeforeBlocks t) right.length) n) := by
    unfold enteredBody copyEnd
    rw [tails]
  refine ⟨_, outS.symm ▸ enteredS.append tailS, outT.symm ▸ enteredT.append tailT, ?_⟩
  simp only [List.length_append, prepCount, observePolyCode_length]
  have exactCount : right.length = (messageBlocks l.bytes.data).length := counts.symm
  have exactTail : n = l.bytes.size % 128 := rfl
  have small : seedUpdateInitial.length + seedUpdateCopySetup.length ≤ 87 := by decide +kernel
  omega

end Crypto.SHA512OneShot.RISCV64
