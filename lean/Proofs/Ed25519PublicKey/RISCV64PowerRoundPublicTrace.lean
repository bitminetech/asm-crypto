import Proofs.Ed25519PublicKey.RISCV64FieldPublicTrace
import Proofs.Ed25519PublicKey.RISCV64PublicSegments
import Proofs.Ed25519PublicKey.RISCV64PowerReference

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg Instruction Access)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (Op execute PublicFlow publicPath)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.X25519.Invert (exponentWord)

private def powerCallInputs : List Reg := [0, 2]
private def powerCallCode (square : Bool) := if square then squareCall else productCall
private def powerCallImage (square : Bool) := if square then powerSquareCallImage else powerProductCallImage
private def powerCallOutputs (square : Bool) := (publicPath (powerCallCode square) powerCallInputs).getD []

private theorem powerCallFlow (square : Bool) :
    publicPath (powerCallCode square) powerCallInputs = some (powerCallOutputs square) := by
  cases square <;> decide +kernel

private theorem powerCallRegisters (square : Bool) :
    ∀ r : Reg, r ∈ [2, 10, 11, 12] → r ∈ powerCallOutputs square := by
  cases square <;> decide +kernel

private theorem subCallLink (square : Bool) (s : CPU) :
    (execute (powerCallCode square) s).reg 1#5 = s.pc + 10#64 := by
  cases square <;> simp (config := {decide := true}) [powerCallCode, squareCall, productCall, execute, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

private theorem powerFieldOperandFlow (square : Bool) {s t : CPU} (same : PublicFlow powerCallInputs s t)
    (out : PublicFlow (powerCallOutputs square) (execute (powerCallCode square) s) (execute (powerCallCode square) t)) :
    PublicFlow fieldPublicRegisters (execute (powerCallCode square) s) (execute (powerCallCode square) t) := by
  refine ⟨out.pc, ?_⟩
  intro r present
  by_cases link : r = 1#5
  · subst r
    exact (subCallLink square s).trans ((congrArg (· + 10#64) same.pc).trans (subCallLink square t).symm)
  · exact out.regs r (powerCallRegisters square r (by simpa [fieldPublicRegisters, link] using present))

set_option maxRecDepth 8192 in
theorem powerFieldCall_sailTracePublic_count (square : Bool) {s t : CPU} {a b : BorrowScope}
    (first : SegmentAccess (powerCallImage square) (powerCallCode square) s (execute (powerCallCode square) s))
    (second : SegmentAccess (powerCallImage square) (powerCallCode square) t (execute (powerCallCode square) t))
    (fs : SegmentAccess FieldOperation.mul.image FieldOperation.mul.program
      (execute (powerCallCode square) s) (execute FieldOperation.mul.program (execute (powerCallCode square) s)))
    (ft : SegmentAccess FieldOperation.mul.image FieldOperation.mul.program
      (execute (powerCallCode square) t) (execute FieldOperation.mul.program (execute (powerCallCode square) t)))
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (execute FieldOperation.mul.program (execute (powerCallCode square) s)) ∧
      BorrowedSailTrace b.protected t es (execute FieldOperation.mul.program (execute (powerCallCode square) t)) ∧
      (execute FieldOperation.mul.program (execute (powerCallCode square) s)).pc =
        (execute FieldOperation.mul.program (execute (powerCallCode square) t)).pc ∧ es.length ≤ 4096 := by
  have code (square : Bool) : Crypto.Poly1305.RISCV64.checkFragment (powerCallImage square) 0 (powerCallCode square) = true := by
    cases square <;> decide +kernel
  have valid (square : Bool) : ((powerCallImage square).all fun bytes =>
      (Crypto.Poly1305.RISCV64.decodeChunk bytes).any Crypto.RISCV64.SailPort.validPoly) = true := by
    cases square <;> decide +kernel
  have decoded (square : Bool) :
      ∀ (m : Crypto.RISCV64.SailPort.Machine) n, Crypto.RISCV64.SailPort.DecodeProfile m →
        n < (powerCallImage square).length →
        Crypto.RISCV64.SailPort.ChunkImageDecodeAt Crypto.RISCV64.SailPort.polyInstruction
          Crypto.Poly1305.RISCV64.decodeChunk (powerCallImage square) m n := by
    cases square
    · exact powerProduct_decode
    · exact powerSquare_decode
  obtain ⟨_, callS, callT, args, callCount⟩ := borrowedSegment_matchedPublic_count first second rs rt (code square) (valid square) (decoded square)
    (powerCallFlow square) same
  obtain ⟨_, performedS, performedT, endPC, bodyCount⟩ := field_sailTracePublic_count .mul fs ft
    (rs.preserved callS.permissions) (rt.preserved callT.permissions) (powerFieldOperandFlow square same args)
  exact ⟨_, callS.append performedS, callT.append performedT, endPC,
    by
      have argsBound : (powerCallCode square).length ≤ 15 := by cases square <;> decide +kernel
      have bodyBound : FieldOperation.mul.program.length ≤ 4080 := by decide +kernel
      simp only [List.length_append, callCount, bodyCount]
      omega⟩

set_option maxRecDepth 8192 in
theorem powerFieldCall_sailTracePublic (square : Bool) {s t : CPU} {a b : BorrowScope}
    (first : SegmentAccess (powerCallImage square) (powerCallCode square) s (execute (powerCallCode square) s))
    (second : SegmentAccess (powerCallImage square) (powerCallCode square) t (execute (powerCallCode square) t))
    (fs : SegmentAccess FieldOperation.mul.image FieldOperation.mul.program
      (execute (powerCallCode square) s) (execute FieldOperation.mul.program (execute (powerCallCode square) s)))
    (ft : SegmentAccess FieldOperation.mul.image FieldOperation.mul.program
      (execute (powerCallCode square) t) (execute FieldOperation.mul.program (execute (powerCallCode square) t)))
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (execute FieldOperation.mul.program (execute (powerCallCode square) s)) ∧
      BorrowedSailTrace b.protected t es (execute FieldOperation.mul.program (execute (powerCallCode square) t)) ∧
      (execute FieldOperation.mul.program (execute (powerCallCode square) s)).pc =
        (execute FieldOperation.mul.program (execute (powerCallCode square) t)).pc := by
  obtain ⟨es, a', b', endPC, _⟩ := powerFieldCall_sailTracePublic_count square first second fs ft rs rt same
  exact ⟨es, a', b', endPC⟩

private theorem powerCallPublic {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    PublicFlow [0, 2] s t := by
  refine ⟨pc, ?_⟩
  intro r present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact sp

private theorem powerLatchTrace {s t : CPU} {a b : BorrowScope}
    (ps : PowerLatchPlacement s) (pt : PowerLatchPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem) (pc : s.pc = t.pc) :
    ∃ es, BorrowedSailTrace a.protected s es (exponentAdvance s) ∧
      BorrowedSailTrace b.protected t es (exponentAdvance t) ∧ es.length = 2 := by
  have downS := borrowedSegment_observed ps.decrement (by decide +kernel) (by decide +kernel) powerDecrement_decode rs
  have downT := borrowedSegment_observed pt.decrement (by decide +kernel) (by decide +kernel) powerDecrement_decode rt
  have dec (u : CPU) : observePolyCode powerDecrementCode u = [[Access.fetch u.pc 2]] := rfl
  have after (u : CPU) : (powerDecremented u).pc = u.pc + 2#64 := rfl
  have branchS := powerBranch_borrowed (powerDecremented s) ps.fetch ps.word (rs.preserved downS.permissions)
  have branchT := powerBranch_borrowed (powerDecremented t) pt.fetch pt.word (rt.preserved downT.permissions)
  have sameDecrement : observePolyCode powerDecrementCode s = observePolyCode powerDecrementCode t := by rw [dec, dec, pc]
  have sameBranch : [[Access.fetch (powerDecremented s).pc 4]] = [[Access.fetch (powerDecremented t).pc 4]] := by
    rw [after, after, pc]
  exact ⟨_, downS.append branchS, (sameDecrement.symm ▸ downT).append (sameBranch.symm ▸ branchT),
    by simp only [List.length_append, observePolyCode_length, List.length_cons, List.length_nil]; decide +kernel⟩

set_option maxRecDepth 8192 in
private theorem powerSelectionTrace {s t : CPU} {a b : BorrowScope}
    (ps : PowerIterationPlacement s) (pt : PowerIterationPlacement t)
    (rs : ScopedPermissions a (powerProbeResult s).mem) (rt : ScopedPermissions b (powerProbeResult t).mem)
    (pc : (powerProbeResult s).pc = (powerProbeResult t).pc)
    (sp : (powerProbeResult s).reg 2#5 = (powerProbeResult t).reg 2#5)
    (choice : exponentBit (powerSquared s) = exponentBit (powerSquared t)) :
    ∃ es, BorrowedSailTrace a.protected (powerProbeResult s) es (powerSelected s) ∧
      BorrowedSailTrace b.protected (powerProbeResult t) es (powerSelected t) ∧
      (powerSelected s).pc = (powerSelected t).pc ∧ es.length ≤ 4096 := by
  by_cases takes : exponentBit (powerSquared s) = true
  · have takesT := choice.symm.trans takes
    unfold powerSelected
    rw [if_pos takes, if_pos takesT]
    exact powerFieldCall_sailTracePublic_count false (ps.productCall takes) (pt.productCall takesT)
      (ps.product takes) (pt.product takesT) rs rt (powerCallPublic pc sp)
  · have skipsT : exponentBit (powerSquared t) ≠ true := fun h => takes (choice.trans h)
    unfold powerSelected
    rw [if_neg takes, if_neg skipsT]
    exact ⟨[], .nil _, .nil _, pc, by decide⟩

structure PowerProbePublicInput (s : CPU) (i : Fin 255) : Prop where
  index : s.reg 9#5 = BitVec.ofNat 64 i.val
  constant : s.mem.read64 (s.reg 18#5 + BitVec.ofNat 64 (8 * (i.val / 64))) = exponentWord (i.val / 64)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem powerIteration_sailTraceMatched_count {s t : CPU} {a b : BorrowScope} (i : Fin 255)
    (ps : PowerIterationPlacement s) (pt : PowerIterationPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5)
    (gs : PowerRoundGeometry s) (gt : PowerRoundGeometry t)
    (indexS : (powerSquared s).reg 9#5 = BitVec.ofNat 64 i.val)
    (indexT : (powerSquared t).reg 9#5 = BitVec.ofNat 64 i.val)
    (sameWord : (powerSquared s).mem.read64 ((powerSquared s).reg 18#5 + BitVec.ofNat 64 (8 * (i.val / 64))) =
      (powerSquared t).mem.read64 ((powerSquared t).reg 18#5 + BitVec.ofNat 64 (8 * (i.val / 64))))
    (table : (powerSquared s).reg 18#5 = (powerSquared t).reg 18#5) :
    ∃ es, BorrowedSailTrace a.protected s es (powerIteration s) ∧
      BorrowedSailTrace b.protected t es (powerIteration t) ∧
      (powerSelected s).pc = (powerSelected t).pc ∧ es.length ≤ 8256 := by
  obtain ⟨_, squareS, squareT, squarePC, squareCount⟩ := powerFieldCall_sailTracePublic_count true ps.squareCall pt.squareCall
    ps.square pt.square rs rt (powerCallPublic pc sp)
  have probeS := exponentProbe_borrowedPublic (powerSquared s) ps.probe (rs.preserved squareS.permissions)
  have probeT := exponentProbe_borrowedPublic (powerSquared t) pt.probe (rt.preserved squareT.permissions)
  have offset : ((BitVec.ofNat 64 i.val >>> 6) <<< 3) = BitVec.ofNat 64 (8 * (i.val / 64)) := exponentIndex i |>.1
  have bit : exponentBit (powerSquared s) = exponentBit (powerSquared t) := by
    unfold exponentBit
    dsimp only
    rw [indexS, indexT, offset, BitVec.add_comm (BitVec.ofNat 64 (8 * (i.val / 64))),
      BitVec.add_comm (BitVec.ofNat 64 (8 * (i.val / 64))) ((powerSquared t).reg 18#5), sameWord]
  have afterS := (exponentProbe_effect (powerSquared s)).pc
  have afterT := (exponentProbe_effect (powerSquared t)).pc
  change (powerSquared s).pc = (powerSquared t).pc at squarePC
  have probeEvents : exponentProbeEvents (powerSquared s).pc ((powerSquared s).reg 9#5) ((powerSquared s).reg 18#5) =
      exponentProbeEvents (powerSquared t).pc ((powerSquared t).reg 9#5) ((powerSquared t).reg 18#5) := by
    rw [squarePC, indexS, indexT, table]
  have probedS := squareS.append probeS
  have probedT := squareT.append (probeEvents.symm ▸ probeT)
  rw [← bit] at afterT
  have nextPC : (powerProbeResult s).pc = (powerProbeResult t).pc :=
    afterS.trans ((congrArg (· + (if exponentBit (powerSquared s) then 24#64 else 34#64)) squarePC).trans afterT.symm)
  have beforeSP := (powerSquare_product s gs.squareEven).stack.trans (sp.trans (powerSquare_product t gt.squareEven).stack.symm)
  have nextSP := (exponentProbe_effect (powerSquared s)).stack.trans
    (beforeSP.trans (exponentProbe_effect (powerSquared t)).stack.symm)
  obtain ⟨_, pickS, pickT, selectedPC, pickCount⟩ := powerSelectionTrace ps pt
    (rs.preserved probedS.permissions) (rt.preserved probedT.permissions) nextPC nextSP bit
  have selectedS := probedS.append pickS
  have selectedT := probedT.append pickT
  obtain ⟨_, latchS, latchT, latchCount⟩ := powerLatchTrace ps.latch pt.latch
    (rs.preserved selectedS.permissions) (rt.preserved selectedT.permissions) selectedPC
  exact ⟨_, selectedS.append latchS, selectedT.append latchT, selectedPC,
    by simp only [List.length_append, exponentProbeEvents, List.length_cons, List.length_nil]; omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem powerIteration_sailTracePublic_count {s t : CPU} {a b : BorrowScope} (i : Fin 255)
    (ps : PowerIterationPlacement s) (pt : PowerIterationPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5)
    (gs : PowerRoundGeometry s) (gt : PowerRoundGeometry t)
    (is : PowerProbePublicInput (powerSquared s) i) (it : PowerProbePublicInput (powerSquared t) i)
    (table : (powerSquared s).reg 18#5 = (powerSquared t).reg 18#5) :
    ∃ es, BorrowedSailTrace a.protected s es (powerIteration s) ∧
      BorrowedSailTrace b.protected t es (powerIteration t) ∧
      (powerSelected s).pc = (powerSelected t).pc ∧ es.length ≤ 8256 :=
  powerIteration_sailTraceMatched_count i ps pt rs rt pc sp gs gt is.index it.index
    (is.constant.trans it.constant.symm) table

set_option maxRecDepth 8192 in
theorem powerIteration_sailTracePublic {s t : CPU} {a b : BorrowScope} (i : Fin 255)
    (ps : PowerIterationPlacement s) (pt : PowerIterationPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5)
    (gs : PowerRoundGeometry s) (gt : PowerRoundGeometry t)
    (is : PowerProbePublicInput (powerSquared s) i) (it : PowerProbePublicInput (powerSquared t) i)
    (table : (powerSquared s).reg 18#5 = (powerSquared t).reg 18#5) :
    ∃ es, BorrowedSailTrace a.protected s es (powerIteration s) ∧
      BorrowedSailTrace b.protected t es (powerIteration t) ∧
      (powerSelected s).pc = (powerSelected t).pc := by
  obtain ⟨es, a', b', selected, _⟩ := powerIteration_sailTracePublic_count i ps pt rs rt pc sp gs gt is it table
  exact ⟨es, a', b', selected⟩

end Crypto.Ed25519.PublicKey.RISCV64
