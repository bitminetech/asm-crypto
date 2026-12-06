import Proofs.SHA512Block.RISCV64BlockCoreSail
import Proofs.Ed25519PublicKey.RISCV64PublicSegments

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (Op execute publicPath PublicFlow)
open Crypto.Reference.SHA512Block (Block)
open Crypto.Ed25519.PublicKey.RISCV64
  (BorrowedSailTrace borrowedReplay_matchedPublic borrowedReplay_matchedPublic_count borrowedSegment_matchedPublic borrowedSegment_matchedPublic_count)

private def publicBlockInputs : List Reg := [0, 2, 10, 11, 25, 28]
private def parseOutputs := (publicPath (inputBlockOps 16) publicBlockInputs).getD []
private def setupOutputs := (publicPath [scheduleStartCode] parseOutputs).getD []
private def scheduleOutputs := (publicPath (scheduleIterations 64) setupOutputs).getD []
private def entryOutputs := (publicPath roundEntryCode scheduleOutputs).getD []
private def loopInputs : List Reg := 24#5 :: entryOutputs
private def loopOutputs := (publicPath (iterateGroups 10) loopInputs).getD []
private def feedOutputs := (publicPath (feedWords 8) loopOutputs).getD []

private theorem scheduleStart_decode (machine : Machine) (i : Nat) (profile : DecodeProfile machine)
    (inside : i < scheduleStartImage.length) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk scheduleStartImage machine i := by
  apply sha512schedulestartDecodeAtStarts machine profile i
  rw [← Option.some.inj sha512schedulestartDecodeStartsComplete]
  exact List.mem_range.mpr inside

private theorem roundEntry_decode (machine : Machine) (i : Nat) (profile : DecodeProfile machine)
    (inside : i < roundEntryImage.length) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk roundEntryImage machine i := by
  apply sha512roundentryDecodeAtStarts machine profile i
  rw [← Option.some.inj sha512roundentryDecodeStartsComplete]
  exact List.mem_range.mpr inside

set_option maxRecDepth 8192 in
private theorem parsedTrace_count {s t : CPU} {blockS blockT : Block} {a b : BorrowScope}
    (is : CoreInput s blockS) (it : CoreInput t blockT)
    (ps : BlockCorePlacement s) (pt : BlockCorePlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow publicBlockInputs s t) :
    ∃ es, BorrowedSailTrace a.protected s es (blockParsed s) ∧
      BorrowedSailTrace b.protected t es (blockParsed t) ∧ PublicFlow parseOutputs (blockParsed s) (blockParsed t) ∧ es.length = (inputBlockOps 16).length := by
  obtain ⟨_, gotS⟩ := inputBlock_replay s is.layout is.counter 16 (by decide) ps.parse.imageBytes ps.parse.executable ps.parse.grants
  obtain ⟨_, gotT⟩ := inputBlock_replay t it.layout it.counter 16 (by decide) pt.parse.imageBytes pt.parse.executable pt.parse.grants
  have flow : publicPath (inputBlockOps 16) publicBlockInputs = some parseOutputs := by decide +kernel
  exact borrowedReplay_matchedPublic_count ps.parse pt.parse gotS gotT rs rt inputLoop_scalar inputBlock_borrowed_decode flow same

set_option maxRecDepth 8192 in
private theorem expandedTrace_count {s t : CPU} {blockS blockT : Block} {a b : BorrowScope}
    (is : CoreInput s blockS) (it : CoreInput t blockT)
    (ps : BlockCorePlacement s) (pt : BlockCorePlacement t)
    (rs : ScopedPermissions a (blockParsed s).mem) (rt : ScopedPermissions b (blockParsed t).mem)
    (same : PublicFlow parseOutputs (blockParsed s) (blockParsed t)) :
    ∃ es, BorrowedSailTrace a.protected (blockParsed s) es (blockScheduled s) ∧
      BorrowedSailTrace b.protected (blockParsed t) es (blockScheduled t) ∧
      PublicFlow scheduleOutputs (blockScheduled s) (blockScheduled t) ∧ es.length ≤ 4096 := by
  have prepare : publicPath [scheduleStartCode] parseOutputs = some setupOutputs := by decide +kernel
  obtain ⟨_, beginS, beginT, publicStart, c0⟩ := borrowedSegment_matchedPublic_count ps.scheduleSetup pt.scheduleSetup rs rt
    (by decide +kernel) (by decide +kernel) scheduleStart_decode prepare same
  have countS := (blockScheduleStart_ready s blockS is).1
  have countT := (blockScheduleStart_ready t blockT it).1
  obtain ⟨_, gotS⟩ := schedule_replay 64 (blockScheduleStart s) (by decide) countS
    ps.schedule.imageBytes ps.schedule.executable ps.schedule.grants
  obtain ⟨_, gotT⟩ := schedule_replay 64 (blockScheduleStart t) (by decide) countT
    pt.schedule.imageBytes pt.schedule.executable pt.schedule.grants
  have flow : publicPath (scheduleIterations 64) setupOutputs = some scheduleOutputs := by decide +kernel
  obtain ⟨_, extendS, extendT, expanded, c1⟩ := borrowedReplay_matchedPublic_count ps.schedule pt.schedule gotS gotT
    (rs.preserved beginS.permissions) (rt.preserved beginT.permissions) scheduleIteration_scalar schedule_borrowed_decode flow publicStart
  refine ⟨_, beginS.append extendS, beginT.append extendT, expanded, ?_⟩
  simp only [List.length_append, c0, c1]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem computeTrace_count {s t : CPU} {a b : BorrowScope}
    (ps : BlockCorePlacement s) (pt : BlockCorePlacement t)
    (rs : ScopedPermissions a (blockScheduled s).mem) (rt : ScopedPermissions b (blockScheduled t).mem)
    (same : PublicFlow scheduleOutputs (blockScheduled s) (blockScheduled t)) :
    ∃ es, BorrowedSailTrace a.protected (blockScheduled s) es (blockRoundsDone s) ∧
      BorrowedSailTrace b.protected (blockScheduled t) es (blockRoundsDone t) ∧
      PublicFlow loopOutputs (blockRoundsDone s) (blockRoundsDone t) ∧ es.length ≤ 8192 := by
  have prepare : publicPath roundEntryCode scheduleOutputs = some entryOutputs := by decide +kernel
  obtain ⟨_, startS, startT, entered, c0⟩ := borrowedSegment_matchedPublic_count ps.roundSetup pt.roundSetup rs rt
    (by decide +kernel) (by decide +kernel) roundEntry_decode prepare same
  have entryS := roundEntry_effect (blockScheduled s)
  have entryT := roundEntry_effect (blockScheduled t)
  have constants : (blockRoundsStart s).reg 24#5 = (blockRoundsStart t).reg 24#5 :=
    entryS.2.2.2.1.trans ((congrArg (· + 0x530#64) same.pc).trans entryT.2.2.2.1.symm)
  have input : PublicFlow loopInputs (blockRoundsStart s) (blockRoundsStart t) := by
    refine ⟨entered.pc, ?_⟩
    intro r member
    rcases List.mem_cons.mp member with rfl | member
    · exact constants
    · exact entered.regs r member
  obtain ⟨_, gotS⟩ := loop_replay 10 (blockRoundsStart s) (by decide) entryS.2.2.2.2.2.1
    ps.rounds.imageBytes ps.rounds.executable ps.rounds.grants
  obtain ⟨_, gotT⟩ := loop_replay 10 (blockRoundsStart t) (by decide) entryT.2.2.2.2.2.1
    pt.rounds.imageBytes pt.rounds.executable pt.rounds.grants
  have flow : publicPath (iterateGroups 10) loopInputs = some loopOutputs := by decide +kernel
  obtain ⟨_, roundsS, roundsT, ended, c1⟩ := borrowedReplay_matchedPublic_count ps.rounds pt.rounds gotS gotT
    (rs.preserved startS.permissions) (rt.preserved startT.permissions) loop_scalar_checked loop_decode_at flow input
  refine ⟨_, startS.append roundsS, startT.append roundsT, ended, ?_⟩
  simp only [List.length_append, c0, c1]
  decide +kernel

set_option maxRecDepth 8192 in
theorem blockCore_sailTracePublic_count {s t : CPU} {blockS blockT : Block} {a b : BorrowScope}
    (is : CoreInput s blockS) (it : CoreInput t blockT) (ps : BlockCorePlacement s) (pt : BlockCorePlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11, 25, 28] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (blockCore s) ∧
      BorrowedSailTrace b.protected t es (blockCore t) ∧ PublicFlow [0, 2, 10, 11] (blockCore s) (blockCore t) ∧ es.length ≤ 16384 := by
  obtain ⟨_, preS, preT, parsed, c0⟩ := parsedTrace_count is it ps pt rs rt same
  obtain ⟨_, expandS, expandT, expanded, c1⟩ := expandedTrace_count is it ps pt
    (rs.preserved preS.permissions) (rt.preserved preT.permissions) parsed
  have preComputeS := preS.append expandS
  have preComputeT := preT.append expandT
  obtain ⟨_, computeS, computeT, computed, c2⟩ := computeTrace_count ps pt
    (rs.preserved preComputeS.permissions) (rt.preserved preComputeT.permissions) expanded
  have preFeedS := preComputeS.append computeS
  have preFeedT := preComputeT.append computeT
  have flow : publicPath (feedWords 8) loopOutputs = some feedOutputs := by decide +kernel
  obtain ⟨_, fedS, fedT, output, c3⟩ := borrowedSegment_matchedPublic_count ps.digest pt.digest
    (rs.preserved preFeedS.permissions) (rt.preserved preFeedT.permissions) feedForward_checked
    feedForward_scalar feedForward_borrowed_decode flow computed
  have subset : ∀ r : Reg, r ∈ [0, 2, 10, 11] → r ∈ feedOutputs := by decide +kernel
  refine ⟨_, preFeedS.append fedS, preFeedT.append fedT, ⟨output.pc, fun r h => output.regs r (subset r h)⟩, ?_⟩
  simp only [List.length_append, c0, c3]
  have small : (inputBlockOps 16).length + (feedWords 8).length ≤ 4096 := by decide +kernel
  omega

set_option maxRecDepth 8192 in
theorem blockCore_sailTracePublic {s t : CPU} {blockS blockT : Block} {a b : BorrowScope}
    (is : CoreInput s blockS) (it : CoreInput t blockT) (ps : BlockCorePlacement s) (pt : BlockCorePlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11, 25, 28] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (blockCore s) ∧
      BorrowedSailTrace b.protected t es (blockCore t) ∧ PublicFlow [0, 2, 10, 11] (blockCore s) (blockCore t) := by
  obtain ⟨es, a, b, f, _⟩ := blockCore_sailTracePublic_count is it ps pt rs rt same
  exact ⟨es, a, b, f⟩

end Crypto.SHA512Block.RISCV64
