import Proofs.Ed25519PublicKey.RISCV64FieldPublicTrace
import Proofs.Ed25519PublicKey.RISCV64PowerABI
import Proofs.Ed25519PublicKey.RISCV64FreezePublicTrace
import Proofs.Ed25519PublicKey.RISCV64PowerPublicTrace

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg Instruction)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (Op execute PublicFlow publicPath)
open Crypto.SHA512Block.RISCV64 (scalar)

private def entryInputs : List Reg := [0, 2, 10, 11]
private def entryOutputs := (publicPath encodeEntryCode entryInputs).getD []
private def powerCallOutputs := (publicPath encodePowerCall entryOutputs).getD []

private theorem exponentAddress (s : CPU) :
    (execute encodePowerCall s).reg 11#5 = s.pc + 2168#64 := by
  simp (config := {decide := true}) [execute, encodePowerCall, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem encode_power_sailTracePublic_count {s t : CPU} {a b : BorrowScope}
    (ps : EncodePlacement s) (pt : EncodePlacement t)
    (ms : EncodeReferencePlacement s) (mt : EncodeReferencePlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (encodeReciprocal s) ∧
      BorrowedSailTrace b.protected t es (encodeReciprocal t) ∧ es.length ≤ 255 * 8256 + 256 := by
  have entryFlow : publicPath encodeEntryCode entryInputs = some entryOutputs := by decide +kernel
  have callFlow : publicPath encodePowerCall entryOutputs = some powerCallOutputs := by decide +kernel
  obtain ⟨_, savedS, savedT, saved, c0⟩ := borrowedSegment_matchedPublic_count ps.entry pt.entry rs rt
    (by decide +kernel) (by decide +kernel) encodeEntry_decode entryFlow same
  obtain ⟨_, callsS, callsT, called, c1⟩ := borrowedSegment_matchedPublic_count ps.power pt.power
    (rs.preserved savedS.permissions) (rt.preserved savedT.permissions)
    (by decide +kernel) (by decide +kernel) encodePower_decode callFlow saved
  have subset : ∀ r : Reg, r ∈ [0, 2, 10, 12] → r ∈ powerCallOutputs := by decide +kernel
  have publicArgs : PublicFlow [0, 2, 10, 11, 12] (encodePowerEntry s) (encodePowerEntry t) := by
    refine ⟨called.pc, ?_⟩
    intro r member
    by_cases table : r = 11#5
    · subst r
      exact (exponentAddress (encodeSaved s)).trans ((congrArg (· + 2168#64) saved.pc).trans (exponentAddress (encodeSaved t)).symm)
    · exact called.regs r (subset r (by simpa [table] using member))
  have preS := savedS.append callsS
  have preT := savedT.append callsT
  obtain ⟨_, powS, powT, c2⟩ := power_sailTracePublic_count ps.powerPath pt.powerPath ms.power mt.power
    (rs.preserved preS.permissions) (rt.preserved preT.permissions) publicArgs
  refine ⟨_, preS.append powS, preT.append powT, ?_⟩
  simp only [List.length_append, c0, c1]
  have small : encodeEntryCode.length + encodePowerCall.length ≤ 128 := by decide +kernel
  omega

private def encodeMulInputs : List Reg := [0, 2, 9]

private theorem linkX (s : CPU) : (encodeXEntry s).reg 1#5 = (encodeReciprocal s).pc + 10#64 := by
  simp (config := {decide := true}) [encodeXEntry, execute, encodeXCall, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

private theorem linkY (s : CPU) : (encodeYEntry s).reg 1#5 = (encodeRawX s).pc + 12#64 := by
  simp (config := {decide := true}) [encodeYEntry, execute, encodeYCall, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

private theorem requireFieldArgs {s t : CPU} {regs : List Reg} (known : PublicFlow regs s t) (link : s.reg 1#5 = t.reg 1#5)
    (present : ∀ r : Reg, r ∈ [2, 10, 11, 12] → r ∈ regs) : PublicFlow fieldPublicRegisters s t := by
  refine ⟨known.pc, ?_⟩
  intro r hr
  by_cases atLink : r = 1#5
  · subst r
    exact link
  · exact known.regs r (present r (by simpa [fieldPublicRegisters, atLink] using hr))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem rawXFlow {s t : CPU} (pc : (encodeRawX s).pc = (encodeRawX t).pc)
    (same : PublicFlow fieldPublicRegisters (encodeXEntry s) (encodeXEntry t))
    (last : PublicFlow encodeMulInputs (encodeReciprocal s) (encodeReciprocal t))
    (ms : EncodeReferencePlacement s) (mt : EncodeReferencePlacement t) :
    PublicFlow encodeMulInputs (encodeRawX s) (encodeRawX t) := by
  have fromS := (field_result .mul _ ms.xEven).registers
  have fromT := (field_result .mul _ mt.xEven).registers
  refine ⟨pc, ?_⟩
  intro r seen
  simp only [encodeMulInputs, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact (fromS 2#5 (by decide)).trans ((same.regs 2#5 (by decide)).trans (fromT 2#5 (by decide)).symm)
  · have keeps (u : CPU) : (encodeXEntry u).reg 9#5 = (encodeReciprocal u).reg 9#5 :=
      Crypto.Poly1305.RISCV64.execute_keeps_register encodeXCall _ _ (by decide +kernel)
    calc
      (encodeRawX s).reg 9#5 = (encodeXEntry s).reg 9#5 := fromS 9#5 (by decide)
      _ = (encodeReciprocal s).reg 9#5 := keeps s
      _ = (encodeReciprocal t).reg 9#5 := last.regs 9#5 (by decide)
      _ = (encodeXEntry t).reg 9#5 := (keeps t).symm
      _ = (encodeRawX t).reg 9#5 := (fromT 9#5 (by decide)).symm

private def xOutputs := (publicPath encodeXCall encodeMulInputs).getD []
private def yOutputs := (publicPath encodeYCall encodeMulInputs).getD []

set_option maxRecDepth 8192 in
theorem encode_products_sailTracePublic_count {s t : CPU} {a b : BorrowScope}
    (ps : EncodePlacement s) (pt : EncodePlacement t)
    (ms : EncodeReferencePlacement s) (mt : EncodeReferencePlacement t)
    (rs : ScopedPermissions a (encodeReciprocal s).mem) (rt : ScopedPermissions b (encodeReciprocal t).mem)
    (same : PublicFlow [0, 2, 9] (encodeReciprocal s) (encodeReciprocal t)) :
    ∃ es, BorrowedSailTrace a.protected (encodeReciprocal s) es (encodeRawY s) ∧
      BorrowedSailTrace b.protected (encodeReciprocal t) es (encodeRawY t) ∧
      PublicFlow [0, 2] (encodeRawY s) (encodeRawY t) ∧ es.length ≤ 8192 := by
  have xFlow : publicPath encodeXCall encodeMulInputs = some xOutputs := by decide +kernel
  have yFlow : publicPath encodeYCall encodeMulInputs = some yOutputs := by decide +kernel
  obtain ⟨_, callXS, callXT, setupX, c0⟩ := borrowedSegment_matchedPublic_count ps.x pt.x rs rt
    (by decide +kernel) (by decide +kernel) encodeX_decode xFlow same
  have xLink := (linkX s).trans ((congrArg (· + 10#64) same.pc).trans (linkX t).symm)
  have xPublic := requireFieldArgs setupX xLink (by decide +kernel)
  obtain ⟨_, mulXS, mulXT, xPC, c1⟩ := field_sailTracePublic_count .mul ps.mulX pt.mulX
    (rs.preserved callXS.permissions) (rt.preserved callXT.permissions) xPublic
  have afterXS := callXS.append mulXS
  have afterXT := callXT.append mulXT
  have xDone := rawXFlow xPC xPublic same ms mt
  obtain ⟨_, callYS, callYT, setupY, c2⟩ := borrowedSegment_matchedPublic_count ps.y pt.y
    (rs.preserved afterXS.permissions) (rt.preserved afterXT.permissions)
    (by decide +kernel) (by decide +kernel) encodeY_decode yFlow xDone
  have yLink := (linkY s).trans ((congrArg (· + 12#64) xDone.pc).trans (linkY t).symm)
  have yPublic := requireFieldArgs setupY yLink (by decide +kernel)
  have yBeforeS := afterXS.append callYS
  have yBeforeT := afterXT.append callYT
  obtain ⟨_, mulYS, mulYT, yPC, c3⟩ := field_sailTracePublic_count .mul ps.mulY pt.mulY
    (rs.preserved yBeforeS.permissions) (rt.preserved yBeforeT.permissions) yPublic
  refine ⟨_, yBeforeS.append mulYS, yBeforeT.append mulYT, ⟨yPC, ?_⟩, ?_⟩
  rotate_left
  · simp only [List.length_append, c0, c1, c2, c3]
    decide +kernel
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact ((field_result .mul _ ms.yEven).registers 2#5 (by decide)).trans
      ((yPublic.regs 2#5 (by decide)).trans ((field_result .mul _ mt.yEven).registers 2#5 (by decide)).symm)

private def frozenXOutputs := (publicPath encodeFreezeXCall [0, 2]).getD []
private def frozenYOutputs := (publicPath encodeFreezeYCall [0, 2]).getD []

private theorem freezeLink (second : Bool) (s : CPU) :
    (execute (if second then encodeFreezeYCall else encodeFreezeXCall) s).reg 1#5 = s.pc + 8#64 := by
  cases second <;> simp (config := {decide := true}) [execute, encodeFreezeXCall, encodeFreezeYCall, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

private theorem freezePublicArgs {s t : CPU} {known : List Reg} (same : PublicFlow known s t)
    (link : s.reg 1#5 = t.reg 1#5) (present : ∀ r : Reg, r ∈ [10, 11] → r ∈ known) :
    PublicFlow [1, 10, 11] s t := by
  refine ⟨same.pc, ?_⟩
  intro r member
  by_cases saved : r = 1#5
  · subst r
    exact link
  · exact same.regs r (present r (by simpa [saved] using member))

private theorem stackPublic {s t : CPU} (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) :
    PublicFlow [0, 2] s t := by
  refine ⟨pc, ?_⟩
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact stack

set_option maxRecDepth 8192 in
theorem encode_freezes_sailTracePublic_count {s t : CPU} {a b : BorrowScope}
    (ps : EncodePlacement s) (pt : EncodePlacement t)
    (rs : ScopedPermissions a (encodeRawY s).mem) (rt : ScopedPermissions b (encodeRawY t).mem)
    (same : PublicFlow [0, 2] (encodeRawY s) (encodeRawY t)) :
    ∃ es, BorrowedSailTrace a.protected (encodeRawY s) es (encodeCanonicalY s) ∧
      BorrowedSailTrace b.protected (encodeRawY t) es (encodeCanonicalY t) ∧
      PublicFlow [0, 2] (encodeCanonicalY s) (encodeCanonicalY t) ∧ es.length ≤ 8192 := by
  have xFlow : publicPath encodeFreezeXCall [0, 2] = some frozenXOutputs := by decide +kernel
  have yFlow : publicPath encodeFreezeYCall [0, 2] = some frozenYOutputs := by decide +kernel
  obtain ⟨_, callXS, callXT, argsX, c0⟩ := borrowedSegment_matchedPublic_count ps.freezeX pt.freezeX rs rt
    (by decide +kernel) (by decide +kernel) encodeFreezeX_decode xFlow same
  have xLink := (freezeLink false (encodeRawY s)).trans ((congrArg (· + 8#64) same.pc).trans (freezeLink false (encodeRawY t)).symm)
  obtain ⟨_, freezeXS, freezeXT, xPC, c1⟩ := freezeCall_sailTracePublic_count ps.frozenX pt.frozenX
    (rs.preserved callXS.permissions) (rt.preserved callXT.permissions) (freezePublicArgs argsX xLink (by decide +kernel))
  have afterXS := callXS.append freezeXS
  have afterXT := callXT.append freezeXT
  have spX := (encodeFreezeX_stack s).trans ((same.regs 2#5 (by decide)).trans (encodeFreezeX_stack t).symm)
  obtain ⟨_, callYS, callYT, argsY, c2⟩ := borrowedSegment_matchedPublic_count ps.freezeY pt.freezeY
    (rs.preserved afterXS.permissions) (rt.preserved afterXT.permissions)
    (by decide +kernel) (by decide +kernel) encodeFreezeY_decode yFlow (stackPublic xPC spX)
  have preYS := afterXS.append callYS
  have preYT := afterXT.append callYT
  have yLink := (freezeLink true (encodeCanonicalX s)).trans ((congrArg (· + 8#64) xPC).trans (freezeLink true (encodeCanonicalX t)).symm)
  obtain ⟨_, freezeYS, freezeYT, yPC, c3⟩ := freezeCall_sailTracePublic_count ps.frozenY pt.frozenY
    (rs.preserved preYS.permissions) (rt.preserved preYT.permissions) (freezePublicArgs argsY yLink (by decide +kernel))
  have spY := (encodeFreezeY_stack s).trans (spX.trans (encodeFreezeY_stack t).symm)
  refine ⟨_, preYS.append freezeYS, preYT.append freezeYT, stackPublic yPC spY, ?_⟩
  simp only [List.length_append, c0, c1, c2, c3]
  decide +kernel

private def finishInputs : List Reg := [0, 2, 8]
private def finishOutputs := (publicPath encodeFinishCode finishInputs).getD []
private def returnPrefix := encodeReturnCode.dropLast

set_option maxRecDepth 8192 in
theorem encode_return_sailTracePublic_count {s t : CPU} {a b : BorrowScope}
    (ps : EncodePlacement s) (pt : EncodePlacement t)
    (rs : ScopedPermissions a (encodeCanonicalY s).mem) (rt : ScopedPermissions b (encodeCanonicalY t).mem)
    (same : PublicFlow [0, 2] (encodeCanonicalY s) (encodeCanonicalY t))
    (destination : (encodeCanonicalY s).reg 8#5 = (encodeCanonicalY t).reg 8#5) :
    ∃ es, BorrowedSailTrace a.protected (encodeCanonicalY s) es (encodeReturned s) ∧
      BorrowedSailTrace b.protected (encodeCanonicalY t) es (encodeReturned t) ∧ es.length ≤ 128 := by
  have publicFinish : PublicFlow finishInputs (encodeCanonicalY s) (encodeCanonicalY t) := by
    refine ⟨same.pc, ?_⟩
    intro r member
    by_cases dst : r = 8#5
    · subst r
      exact destination
    · exact same.regs r (by simpa [finishInputs, dst] using member)
  have flow : publicPath encodeFinishCode finishInputs = some finishOutputs := by decide +kernel
  obtain ⟨_, finishS, finishT, stored, c0⟩ := borrowedSegment_matchedPublic_count ps.finish pt.finish rs rt
    (by decide +kernel) (by decide +kernel) encodeFinish_decode flow publicFinish
  have subset : ∀ r : Reg, r ∈ [0, 2] → r ∈ finishOutputs := by decide +kernel
  have returned : observePolyCode encodeReturnCode (encodeStored s) = observePolyCode encodeReturnCode (encodeStored t) := by
    rw [show encodeReturnCode = returnPrefix ++ [scalar .ret 2] by decide +kernel]
    exact scalarReturn_observedPublic ⟨stored.pc, fun r h => stored.regs r (subset r h)⟩ (by decide +kernel)
  have returnS := borrowedSegment_observed ps.ret (by decide +kernel) (by decide +kernel) encodeRet_decode
    (rs.preserved finishS.permissions)
  have returnT := borrowedSegment_observed pt.ret (by decide +kernel) (by decide +kernel) encodeRet_decode
    (rt.preserved finishT.permissions)
  refine ⟨_, finishS.append returnS, finishT.append (returned.symm ▸ returnT), ?_⟩
  simp only [List.length_append, c0, observePolyCode_length]
  decide +kernel

theorem savedCursor (s : CPU) : (encodeSaved s).pc = s.pc + 32#64 := by
  unfold encodeSaved encodeEntryCode
  rw [Crypto.Poly1305.RISCV64.execute_append]
  have cursor := (Crypto.Poly1305.RISCV64.caller_enter_execution s 96).2.1
  change (execute (Crypto.Poly1305.RISCV64.callerEnter 96) s).pc + 2#64 + 2#64 = _
  rw [cursor, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem encodedPowerLink (s : CPU) : (encodePowerEntry s).reg 1#5 = (encodeSaved s).pc + 18#64 := by
  simp (config := {decide := true}) [encodePowerEntry, execute, encodePowerCall, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

private theorem encodePointPointer (s : CPU) : (encodePowerEntry s).reg 9#5 = s.reg 11#5 := by
  have calls : (encodePowerEntry s).reg 9#5 = (encodeSaved s).reg 9#5 :=
    Crypto.Poly1305.RISCV64.execute_keeps_register encodePowerCall _ _ (by decide +kernel)
  have saved : (encodeSaved s).reg 9#5 = (execute (Crypto.Poly1305.RISCV64.callerEnter 96) s).reg 11#5 := by
    unfold encodeSaved encodeEntryCode
    rw [Crypto.Poly1305.RISCV64.execute_append]
    simp (config := {decide := true}) [execute, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      CPU.reg, CPU.put, CPU.advance]
  have caller : (execute (Crypto.Poly1305.RISCV64.callerEnter 96) s).reg 11#5 = s.reg 11#5 := by
    let post := s.put 2#5 (Crypto.Poly1305.RISCV64.reservedStack s 96)
    have raw : (execute (Crypto.Poly1305.RISCV64.callerEnter 96) s).regs = post.regs :=
      (Crypto.Poly1305.RISCV64.caller_enter_execution s 96).1
    have initial : (execute (Crypto.Poly1305.RISCV64.callerEnter 96) s).reg 11#5 = post.reg 11#5 := by
      unfold CPU.reg
      rw [raw]
    refine initial.trans ?_
    unfold post
    rw [Crypto.RISCV64.reg_put, if_neg (by decide : (11#5 : Reg) ≠ 2#5)]
    rfl
  exact calls.trans (saved.trans caller)

set_option maxRecDepth 8192 in
private theorem poweredFlow {s t : CPU}
    (same : PublicFlow [0, 2, 10, 11] s t)
    (ms : EncodeReferencePlacement s) (mt : EncodeReferencePlacement t)
    (fs : SavedCallerReturn (encodePowerEntry s) (powerCopied (encodePowerEntry s)))
    (ft : SavedCallerReturn (encodePowerEntry t) (powerCopied (encodePowerEntry t))) :
    PublicFlow [0, 2, 9] (encodeReciprocal s) (encodeReciprocal t) := by
  have abiS := powerReturned_abi (encodePowerEntry s) ms.power.round fs
  have abiT := powerReturned_abi (encodePowerEntry t) mt.power.round ft
  have savedPC := (savedCursor s).trans ((congrArg (· + 32#64) same.pc).trans (savedCursor t).symm)
  have pcS := abiS.returns.trans (encodedPowerLink s)
  have pcT := abiT.returns.trans (encodedPowerLink t)
  refine ⟨pcS.trans ((congrArg (· + 18#64) savedPC).trans pcT.symm), ?_⟩
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · have stack (u : CPU) : (encodePowerEntry u).reg 2#5 =
        Crypto.Poly1305.RISCV64.reservedStack u 96 :=
      (encodePowerEntry_stack u).trans (encodeSaved_stack u)
    have publicSP : Crypto.Poly1305.RISCV64.reservedStack s 96 =
        Crypto.Poly1305.RISCV64.reservedStack t 96 :=
      congrArg (· - BitVec.ofNat 64 (96 + 112)) (same.regs 2#5 (by decide))
    exact (abiS.stack.trans (stack s)).trans (publicSP.trans (abiT.stack.trans (stack t)).symm)
  · exact ((abiS.regs ⟨2, by decide⟩).trans (encodePointPointer s)).trans
      ((same.regs 11#5 (by decide)).trans ((abiT.regs ⟨2, by decide⟩).trans (encodePointPointer t)).symm)

set_option maxRecDepth 8192 in
theorem encode_sailTracePublic_count {s t : CPU} {a b : BorrowScope}
    (ps : EncodePlacement s) (pt : EncodePlacement t)
    (ms : EncodeReferencePlacement s) (mt : EncodeReferencePlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11] s t)
    (fs : SavedCallerReturn (encodePowerEntry s) (powerCopied (encodePowerEntry s)))
    (ft : SavedCallerReturn (encodePowerEntry t) (powerCopied (encodePowerEntry t))) :
    ∃ es, BorrowedSailTrace a.protected s es (encodeReturned s) ∧
      BorrowedSailTrace b.protected t es (encodeReturned t) ∧ es.length ≤ 255 * 8256 + 16768 := by
  obtain ⟨_, reciprocalS, reciprocalT, c0⟩ := encode_power_sailTracePublic_count ps pt ms mt rs rt same
  obtain ⟨_, productsS, productsT, raw, c1⟩ := encode_products_sailTracePublic_count ps pt ms mt
    (rs.preserved reciprocalS.permissions) (rt.preserved reciprocalT.permissions) (poweredFlow same ms mt fs ft)
  have throughProductsS := reciprocalS.append productsS
  have throughProductsT := reciprocalT.append productsT
  obtain ⟨_, frozenS, frozenT, canonical, c2⟩ := encode_freezes_sailTracePublic_count ps pt
    (rs.preserved throughProductsS.permissions) (rt.preserved throughProductsT.permissions) raw
  have throughFreezesS := throughProductsS.append frozenS
  have throughFreezesT := throughProductsT.append frozenT
  have dst := ms.readable.target.trans ((same.regs 10#5 (by decide)).trans mt.readable.target.symm)
  obtain ⟨_, returnS, returnT, c3⟩ := encode_return_sailTracePublic_count ps pt
    (rs.preserved throughFreezesS.permissions) (rt.preserved throughFreezesT.permissions) canonical dst
  refine ⟨_, throughFreezesS.append returnS, throughFreezesT.append returnT, ?_⟩
  simp only [List.length_append]
  omega

set_option maxRecDepth 8192 in
theorem encode_power_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (ps : EncodePlacement s) (pt : EncodePlacement t)
    (ms : EncodeReferencePlacement s) (mt : EncodeReferencePlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (encodeReciprocal s) ∧
      BorrowedSailTrace b.protected t es (encodeReciprocal t) := by
  obtain ⟨es, hs, ht, _⟩ := encode_power_sailTracePublic_count ps pt ms mt rs rt same
  exact ⟨es, hs, ht⟩

set_option maxRecDepth 8192 in
theorem encode_products_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (ps : EncodePlacement s) (pt : EncodePlacement t)
    (ms : EncodeReferencePlacement s) (mt : EncodeReferencePlacement t)
    (rs : ScopedPermissions a (encodeReciprocal s).mem) (rt : ScopedPermissions b (encodeReciprocal t).mem)
    (same : PublicFlow [0, 2, 9] (encodeReciprocal s) (encodeReciprocal t)) :
    ∃ es, BorrowedSailTrace a.protected (encodeReciprocal s) es (encodeRawY s) ∧
      BorrowedSailTrace b.protected (encodeReciprocal t) es (encodeRawY t) ∧
      PublicFlow [0, 2] (encodeRawY s) (encodeRawY t) := by
  obtain ⟨es, hs, ht, flow, _⟩ := encode_products_sailTracePublic_count ps pt ms mt rs rt same
  exact ⟨es, hs, ht, flow⟩

set_option maxRecDepth 8192 in
theorem encode_freezes_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (ps : EncodePlacement s) (pt : EncodePlacement t)
    (rs : ScopedPermissions a (encodeRawY s).mem) (rt : ScopedPermissions b (encodeRawY t).mem)
    (same : PublicFlow [0, 2] (encodeRawY s) (encodeRawY t)) :
    ∃ es, BorrowedSailTrace a.protected (encodeRawY s) es (encodeCanonicalY s) ∧
      BorrowedSailTrace b.protected (encodeRawY t) es (encodeCanonicalY t) ∧
      PublicFlow [0, 2] (encodeCanonicalY s) (encodeCanonicalY t) := by
  obtain ⟨es, hs, ht, flow, _⟩ := encode_freezes_sailTracePublic_count ps pt rs rt same
  exact ⟨es, hs, ht, flow⟩

set_option maxRecDepth 8192 in
theorem encode_return_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (ps : EncodePlacement s) (pt : EncodePlacement t)
    (rs : ScopedPermissions a (encodeCanonicalY s).mem) (rt : ScopedPermissions b (encodeCanonicalY t).mem)
    (same : PublicFlow [0, 2] (encodeCanonicalY s) (encodeCanonicalY t))
    (destination : (encodeCanonicalY s).reg 8#5 = (encodeCanonicalY t).reg 8#5) :
    ∃ es, BorrowedSailTrace a.protected (encodeCanonicalY s) es (encodeReturned s) ∧
      BorrowedSailTrace b.protected (encodeCanonicalY t) es (encodeReturned t) := by
  obtain ⟨es, hs, ht, _⟩ := encode_return_sailTracePublic_count ps pt rs rt same destination
  exact ⟨es, hs, ht⟩

set_option maxRecDepth 8192 in
theorem encode_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (ps : EncodePlacement s) (pt : EncodePlacement t)
    (ms : EncodeReferencePlacement s) (mt : EncodeReferencePlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11] s t)
    (fs : SavedCallerReturn (encodePowerEntry s) (powerCopied (encodePowerEntry s)))
    (ft : SavedCallerReturn (encodePowerEntry t) (powerCopied (encodePowerEntry t))) :
    ∃ es, BorrowedSailTrace a.protected s es (encodeReturned s) ∧
      BorrowedSailTrace b.protected t es (encodeReturned t) := by
  obtain ⟨es, hs, ht, _⟩ := encode_sailTracePublic_count ps pt ms mt rs rt same fs ft
  exact ⟨es, hs, ht⟩

end Crypto.Ed25519.PublicKey.RISCV64
