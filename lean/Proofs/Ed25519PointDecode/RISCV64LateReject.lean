import Proofs.Ed25519PointDecode.RISCV64InitialFields

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort (RAMWindow Machine ScalarBoard StateAgrees OpSchedule SystemRegistersAgree)
open Crypto.Ed25519.PublicKey.RISCV64 (NativeOp nativeInstruction CallerText BorrowedSailTrace)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (execute callerLeave savedBase caller_enter_saved dataEvents)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLib.Base.ByteOrder (toLE ofLE)

set_option maxRecDepth 16000 in
theorem restoreDecoderSavedFrame {original s out : CPU} (valid : (frameArea original).Valid)
    (sp : s.reg 2#5 = (frameArea original).base)
    (saved : ∀ p, (saveArea original).Contains p → s.mem.cells p = (savedFrame original).mem.cells p)
    (pc : out.pc = s.mem.read64 (s.reg 2#5 + 352#64) &&& ~~~(1#64))
    (stack : out.reg 2#5 = s.reg 2#5 + 464#64)
    (slots : ∀ slot ∈ Crypto.HMACSHA256.RISCV64.frameSlots,
      out.reg slot.register = s.mem.read64 (Crypto.Poly1305.RISCV64.frameSlotAddress 352 s slot)) :
    out.pc = original.reg 1#5 &&& ~~~(1#64) ∧ out.reg 2#5 = original.reg 2#5 ∧
    ∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      original.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register := by
  have slotAddress (i : Nat) :
      s.reg 2#5 + BitVec.ofNat 64 (352 + 8 * i) = savedBase original + BitVec.ofNat 64 (8 * i) := by
    rw [sp, BitVec.ofNat_add]
    unfold frameArea savedBase
    simp only
    bv_omega
  have preserved (i : Fin 13) :
      s.mem.read64 (savedBase original + BitVec.ofNat 64 (8 * i.val)) =
        original.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register := by
    refine (read64_eq_of_cells _ ?_).trans (caller_enter_saved original 352 i)
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply saved
    exact caller_region_contains_offset (saveArea original) (saveArea_valid valid) (8 * i.val + j.val)
      (by change 8 * i.val + j.val < 104; have := i.isLt; have := j.isLt; omega)
  refine ⟨pc.trans ?_, stack.trans ?_, ?_⟩
  · rw [show s.reg 2#5 + 352#64 = savedBase original by simpa using slotAddress 0]
    have word := preserved ⟨0, by decide⟩
    change s.mem.read64 (savedBase original + 0#64) = original.reg 1#5 at word
    rw [BitVec.add_zero] at word
    exact congrArg (· &&& ~~~(1#64)) word
  · rw [sp]
    unfold frameArea
    simp only
    bv_omega
  · intro i
    let slot := Crypto.HMACSHA256.RISCV64.frameSlot i.val
    have member : slot ∈ Crypto.HMACSHA256.RISCV64.frameSlots :=
      Crypto.HMACSHA256.RISCV64.frameSlot_mem i
    have index : slot.index = i.val := Crypto.HMACSHA256.RISCV64.frameSlot_index i
    have read := slots slot member
    unfold Crypto.Poly1305.RISCV64.frameSlotAddress Crypto.Poly1305.RISCV64.savedOffset at read
    rw [index, slotAddress] at read
    exact read.trans (preserved i)


set_option maxRecDepth 16000 in
theorem rejectWithSavedFrame {original s : CPU} (valid : (frameArea original).Valid)
    (sp : s.reg 2#5 = (frameArea original).base)
    (saved : ∀ p, (saveArea original).Contains p → s.mem.cells p = (savedFrame original).mem.cells p) :
    let out := execute (rejectStatus :: callerLeave 352) s
    out.pc = original.reg 1#5 &&& ~~~(1#64) ∧ out.reg 10#5 = 5#64 ∧ out.reg 2#5 = original.reg 2#5 ∧
    (∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      original.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register) ∧ out.mem = s.mem := by
  obtain ⟨pc, mem, status, stack, slots⟩ := rejectReturn_effect s
  obtain ⟨exit, sp, registers⟩ := restoreDecoderSavedFrame valid sp saved pc stack slots
  exact ⟨exit, status, sp, registers, mem⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
theorem nonsquareReturnSail {base : Addr} {root : BorrowScope} {original start : CPU}
    {events : List (List Crypto.RISCV64.Access)} {ordinate : PointEncode.Encoding}
    (reaches : BorrowedSailTrace root.protected original events start)
    (count : events.length ≤ 18 * fieldStageBound + 96)
    (ctx : PrefixContext base root start) (pc : start.pc = base + 292#64)
    (candidate : CandidateValues start ordinate) (invalid : checkRoot (candidateCalls ordinate) = none)
    (firstData : let selected := execute (selectRoot 32) start
      ∀ a ∈ dataEvents firstCheck selected, a.permitted selected.mem = true ∧ RAMWindow a.span.1 a.span.2)
    (secondData : let compared := execute firstCheck (execute (selectRoot 32) start)
      ∀ a ∈ dataEvents secondCheck compared, a.permitted compared.mem = true ∧ RAMWindow a.span.1 a.span.2)
    (leaveData : let failed := execute secondCheck (execute firstCheck (execute (selectRoot 32) start))
      ∀ a ∈ dataEvents (rejectStatus :: callerLeave 352) failed,
        a.permitted failed.mem = true ∧ RAMWindow a.span.1 a.span.2)
    (valid : (frameArea original).Valid) (sp : start.reg 2#5 = (frameArea original).base)
    (saved : ∀ p, (saveArea original).Contains p → start.mem.cells p = (savedFrame original).mem.cells p)
    (env : MemorySchedule root.protected) (tick : Nat)
    (m : Machine) (board : ScalarBoard m) (view : StateAgrees m original) :
    ∃ suffix next actual,
      OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env tick m original suffix next actual ∧
      StateAgrees next actual ∧ SystemRegistersAgree m next ∧ suffix.length ≤ 23 * fieldStageBound + 384 ∧
      (∃ serial, BorrowedSailTrace root.protected original suffix serial ∧ BorrowAgreement root.protected serial actual) ∧
      actual.pc = original.reg 1#5 &&& ~~~(1#64) ∧ actual.reg 10#5 = 5#64 ∧
      actual.reg 2#5 = original.reg 2#5 ∧
      (∀ i : Fin 13, actual.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
        original.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register) ∧
      (∀ p, root.protected p → actual.mem.cells p = start.mem.cells p) ∧
      ∃ tail, suffix = events ++ tail ∧
        PublicTrace base original (rootTestParts ordinate ++ [.control .reject]) tail := by
  let selected := execute (selectRoot 32) start
  let first := execute firstCheck selected
  let second := execute secondCheck first
  have aligned : base.toNat % 2 = 0 := by have h := ctx.placement.baseAligned; omega
  have bad : selectedRoot ordinate = none := by
    have reference := selectedRoot_reference ordinate
    rw [invalid] at reference
    cases known : selectedRoot ordinate with
    | none => rfl
    | some choice => rw [known] at reference; cases reference
  have startSail := selectRootSail false ctx.wrapper pc (evenSite aligned (by decide) pc) ctx.rights
  have startPath : BorrowedSailTrace root.protected start _ selected := startSail
  obtain ⟨p0, m0, s0, _, _, _⟩ := selectRoot_effect start 32#64
  have firstSite : selected.pc = base + 296#64 := by
    change selected.pc = _ at p0
    rw [p0, pc, BitVec.add_assoc]
    rfl
  have firstSail := firstCheckSail (ctx.wrapper.native startPath) firstSite
    (evenSite aligned (by decide) firstSite) (ctx.rights.preserved startPath.permissions) firstData
  obtain ⟨p1, m1, s1⟩ := firstCheck_effect selected
  have firstValues : CandidateValues selected ordinate := candidate.memo m0 s0
  have noFirst : ¬ofLE (testValue ordinate) = ofLE (positiveValue ordinate) := by
    intro h
    rw [selectedRoot, if_pos h] at bad
    cases bad
  have secondSite : first.pc = base + 344#64 := by
    change first.pc = selected.pc + (if sameWords selected 224 128 then 116#64 else 48#64) at p1
    rw [p1, if_neg (fun matchWords => noFirst (firstValues.firstCondition.mp matchWords)),
      firstSite, BitVec.add_assoc]
    rfl
  have both := startPath.append firstSail
  have secondSail := secondCheckSail (ctx.wrapper.native both) secondSite
    (evenSite aligned (by decide) secondSite) (ctx.rights.preserved both.permissions) secondData
  obtain ⟨p2, m2, s2⟩ := secondCheck_effect first
  have secondValues : CandidateValues first ordinate := firstValues.memo m1 s1
  have noSecond : ¬ofLE (testValue ordinate) = ofLE (negativeValue ordinate) := by
    intro h
    rw [selectedRoot, if_neg noFirst, if_pos h] at bad
    cases bad
  have leaveSite : second.pc = base + 556#64 := by
    change second.pc = first.pc + (if sameWords first 224 192 then 48#64 else 212#64) at p2
    rw [p2, if_neg (fun matchWords => noSecond (secondValues.secondCondition.mp matchWords)),
      secondSite, BitVec.add_assoc]
    rfl
  have checked := both.append secondSail
  have tail := rejectSailPath (ctx.wrapper.native checked) leaveSite (evenSite aligned (by decide) leaveSite)
    (ctx.rights.preserved checked.permissions) leaveData
  have holds : second.mem = start.mem := m2.trans (m1.trans m0)
  have stack : second.reg 2#5 = (frameArea original).base := s2.trans (s1.trans (s0.trans sp))
  have kept (p : Addr) (h : (saveArea original).Contains p) :
      second.mem.cells p = (savedFrame original).mem.cells p := by rw [holds]; exact saved p h
  obtain ⟨done, actual, taken, agree, protect, sys⟩ :=
    (reaches.append (checked.append tail)).schedule env tick original (BorrowAgreement.refl _ _) m board view
  obtain ⟨exit, status, finalSP, regs, memory⟩ := rejectWithSavedFrame valid stack kept
  change BorrowAgreement root.protected (execute (rejectStatus :: callerLeave 352) second) actual at protect
  have reg (r : BitVec 5) : actual.reg r = (execute (rejectStatus :: callerLeave 352) second).reg r := by
    simp only [CPU.reg, protect.registers]
  refine ⟨_, done, actual, taken, agree, sys, ?_, ⟨_, reaches.append (checked.append tail), protect⟩, protect.pc.symm.trans exit, (reg _).trans status,
    (reg _).trans finalSP, fun i => (reg _).trans (regs i), ?_, ?_⟩
  · simp only [List.length_append, Crypto.Ed25519.PublicKey.RISCV64.observePolyCode_length]
    have h : (selectRoot (selectionSlot false)).length + firstCheck.length + secondCheck.length +
        (rejectStatus :: callerLeave 352).length ≤ 128 := by decide +kernel
    omega
  · intro p h
    exact (protect.memory p h).symm.trans (congrArg (·.cells p) (memory.trans holds))
  · have firstTrace := (PublicTrace.single
      (PublicPart.localControl .selectDirect (by decide) (by decide) pc sp)).append (PublicTrace.single
      (PublicPart.localControl .first (by decide) (by decide) firstSite (s0.trans sp)))
    have secondTrace := PublicTrace.single (PublicPart.localControl .second (by decide) (by decide)
      secondSite (s1.trans (s0.trans sp)))
    have leaveTrace := PublicTrace.single (PublicPart.localControl .reject (by decide) (by decide) leaveSite stack)
    exact ⟨_, rfl, by simpa only [rootTestParts, if_neg noFirst] using
      (firstTrace.append secondTrace).append leaveTrace⟩

end Crypto.Ed25519.PointDecode.RISCV64
