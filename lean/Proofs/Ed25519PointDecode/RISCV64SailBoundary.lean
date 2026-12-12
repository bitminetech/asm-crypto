import Proofs.Ed25519PointDecode.RISCV64PublicParts

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op execute callerEnter callerLeave checkFragment dataEvents)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace observePolyCode observePolyCode_length NativeOp nativeInstruction)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem entrySailPath {scope : BorrowScope} {base : Addr} {s : CPU}
    (text : CallerText linkedText base 590 s) (pc : s.pc = base)
    (even : s.pc.toNat % 2 = 0)
    (permissions : ScopedPermissions scope s.mem)
    (data : ∀ a ∈ dataEvents (callerEnter 352 ++ readInput ++ writeOrdinate) s,
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2) :
    let code := callerEnter 352 ++ readInput ++ writeOrdinate
    BorrowedSailTrace scope.protected s (observePolyCode code s) (execute code s) := by
  apply segment (start := 0) (count := 26) _ text (by change s.pc = base + 0#64; simpa using pc) even
  · decide +kernel
  · unfold ChunkPacked; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact permissions
  · exact data

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem rejectSailPath {scope : BorrowScope} {base : Addr} {s : CPU}
    (text : CallerText linkedText base 590 s) (pc : s.pc = base + 556#64)
    (even : s.pc.toNat % 2 = 0)
    (permissions : ScopedPermissions scope s.mem)
    (data : ∀ a ∈ dataEvents (rejectStatus :: callerLeave 352) s,
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2) :
    BorrowedSailTrace scope.protected s (observePolyCode (rejectStatus :: callerLeave 352) s)
      (execute (rejectStatus :: callerLeave 352) s) := by
  apply segment (start := 201) (count := 16) _ text pc even
  · decide +kernel
  · unfold ChunkPacked; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact permissions
  · exact data

set_option maxRecDepth 16000 in
theorem wordsSailPath {scope : BorrowScope} {base : Addr} {s : CPU}
    (text : CallerText linkedText base 590 s) (pc : s.pc = base + 64#64)
    (even : s.pc.toNat % 2 = 0) (permissions : ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s (observePolyCode rangeWords s) (execute rangeWords s) := by
  apply segment (start := 26) (count := 3) _ text pc even
  · decide +kernel
  · unfold ChunkPacked; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact permissions
  · intro a h
    have empty : dataEvents rangeWords s = [] := rfl
    rw [empty] at h
    exact False.elim (List.not_mem_nil h)

set_option maxRecDepth 16000 in
theorem topSailPath {scope : BorrowScope} {base : Addr} {s : CPU}
    (text : CallerText linkedText base 590 s) (pc : s.pc = base + 74#64)
    (even : s.pc.toNat % 2 = 0) (permissions : ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s (observePolyCode rangeTop s) (execute rangeTop s) := by
  apply segment (start := 29) (count := 2) _ text pc even
  · decide +kernel
  · unfold ChunkPacked; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact permissions
  · intro a h
    have empty : dataEvents rangeTop s = [] := rfl
    rw [empty] at h
    exact False.elim (List.not_mem_nil h)

set_option maxRecDepth 16000 in
theorem lowSailPath {scope : BorrowScope} {base : Addr} {s : CPU}
    (text : CallerText linkedText base 590 s) (pc : s.pc = base + 82#64)
    (even : s.pc.toNat % 2 = 0) (permissions : ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s (observePolyCode rangeLow s) (execute rangeLow s) := by
  apply segment (start := 31) (count := 2) _ text pc even
  · decide +kernel
  · unfold ChunkPacked; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact permissions
  · intro a h
    have empty : dataEvents rangeLow s = [] := rfl
    rw [empty] at h
    exact False.elim (List.not_mem_nil h)

private theorem evenOffset (base : Addr) (aligned : base.toNat % 2 = 0)
    (amount : Addr) (even : amount.toNat % 2 = 0) : (base + amount).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, aligned, even]

theorem guardSailPath {scope : BorrowScope} {base : Addr} {s original : CPU}
    (text : CallerText linkedText base 590 s) (pc : s.pc = base + 64#64)
    (baseEven : base.toNat % 2 = 0) (permissions : ScopedPermissions scope s.mem)
    (sp : s.reg 2#5 = localStack original) :
    ∃ events, BorrowedSailTrace scope.protected s events (runRange s) ∧ events.length ≤ 32 ∧
      PublicTrace base original (guardParts (guardWords s)) events := by
  have evenAt (t : CPU) (off : Addr) (site : t.pc = base + off) (aligned : off.toNat % 2 = 0) :
      t.pc.toNat % 2 = 0 := by rw [site]; exact evenOffset base baseEven off aligned
  have transfer (t : CPU) (mem : t.mem = s.mem) :
      CallerText linkedText base 590 t ∧ ScopedPermissions scope t.mem := by
    refine ⟨⟨?_, text.ram, mem.symm ▸ text.exec, text.length⟩, mem.symm ▸ permissions⟩
    intro j small
    rw [mem]
    exact text.loaded j small
  have w := wordsSailPath text pc (evenAt s _ pc (by decide)) permissions
  have obsW := PublicTrace.single (PublicPart.localControl .words (by decide) (by decide) pc sp)
  let afterWords := execute rangeWords s
  unfold runRange
  dsimp only
  by_cases words : afterWords.pc = s.pc + 10#64
  · rw [if_pos words]
    have wordsPC : afterWords.pc = base + 74#64 := by
      rw [words, pc, BitVec.add_assoc]
      rfl
    obtain ⟨_, _, _, allOnes, _, wordsMem⟩ := words_effect s
    obtain ⟨textW, permW⟩ := transfer afterWords wordsMem
    have t := topSailPath textW wordsPC (evenAt afterWords _ wordsPC (by decide)) permW
    have spW : afterWords.reg 2#5 = localStack original := (words_effect s).2.2.2.2.1.trans sp
    have obsT := PublicTrace.single (PublicPart.localControl .top (by decide) (by decide) wordsPC spW)
    let afterTop := execute rangeTop afterWords
    by_cases top : afterTop.pc = s.pc + 18#64
    · rw [if_pos top]
      have topPC : afterTop.pc = base + 82#64 := by
        rw [top, pc, BitVec.add_assoc]
        rfl
      obtain ⟨_, _, stackT, topMem⟩ := top_effect afterWords allOnes
      obtain ⟨textT, permT⟩ := transfer afterTop (topMem.trans wordsMem)
      have l := lowSailPath textT topPC (evenAt afterTop _ topPC (by decide)) permT
      have obsL := PublicTrace.single (PublicPart.localControl .low (by decide) (by decide) topPC (stackT.trans spW))
      refine ⟨_, w.append (t.append l), by simp only [List.length_append, observePolyCode_length]; decide +kernel, ?_⟩
      simpa only [guardParts, if_pos ((wordChoice s).mp words), if_pos ((topChoice s words).mp top)] using
        obsW.append (obsT.append obsL)
    · rw [if_neg top]
      refine ⟨_, w.append t, by simp only [List.length_append, observePolyCode_length]; decide +kernel, ?_⟩
      simpa only [guardParts, if_pos ((wordChoice s).mp words), if_neg (fun h => top ((topChoice s words).mpr h)),
        List.append_nil] using obsW.append obsT
  · rw [if_neg words]
    refine ⟨_, w, by rw [observePolyCode_length]; decide +kernel, ?_⟩
    simpa only [guardParts, if_neg (fun h => words ((wordChoice s).mpr h)), List.append_nil] using obsW

def guardedOrdinate (s : CPU) : Nat :=
  assemble (s.reg 28#5).toNat (s.reg 29#5).toNat (s.reg 30#5).toNat (s.reg 31#5).toNat

def rejectAfterRange (s : CPU) : CPU := execute (rejectStatus :: callerLeave 352) (runRange s)

theorem rangeRejectSailPath {scope : BorrowScope} {base : Addr} {s original : CPU}
    (text : CallerText linkedText base 590 s) (pc : s.pc = base + 64#64)
    (baseEven : base.toNat % 2 = 0) (permissions : ScopedPermissions scope s.mem)
    (masked : (s.reg 31#5).toNat < 2 ^ 63) (outsideField : PointEncode.prime ≤ guardedOrdinate s)
    (data : ∀ a ∈ dataEvents (rejectStatus :: callerLeave 352) (runRange s),
      a.permitted (runRange s).mem = true ∧ RAMWindow a.span.1 a.span.2)
    (stack : s.reg 2#5 = localStack original) :
    ∃ events, BorrowedSailTrace scope.protected s events (rejectAfterRange s) ∧ events.length ≤ 64 ∧
      PublicTrace base original (guardParts (guardWords s) ++ [.control .reject]) events := by
  obtain ⟨prior, guard, count, observed⟩ := guardSailPath text pc baseEven permissions stack
  obtain ⟨edge, mem, finalStack⟩ := runRange_effect s masked
  change (runRange s).pc = s.pc + (if PointEncode.prime ≤ guardedOrdinate s then _ else _) at edge
  rw [if_pos outsideField, pc, BitVec.add_assoc] at edge
  change (runRange s).pc = base + 556#64 at edge
  have linked : CallerText linkedText base 590 (runRange s) := by
    refine ⟨?_, text.ram, mem.symm ▸ text.exec, text.length⟩
    intro j small
    rw [mem]
    exact text.loaded j small
  have even : (runRange s).pc.toNat % 2 = 0 := by
    rw [edge]
    exact evenOffset base baseEven _ (by decide)
  have tail := rejectSailPath linked edge even (mem.symm ▸ permissions) data
  refine ⟨_, guard.append tail, ?_, observed.append (PublicTrace.single
    (PublicPart.localControl .reject (by decide) (by decide) edge (finalStack.trans stack)))⟩
  simp only [List.length_append, observePolyCode_length]
  have fit : (rejectStatus :: callerLeave 352).length ≤ 32 := by decide +kernel
  omega

theorem rangeRejectSailRetires {scope : BorrowScope} {base : Addr} {s t : CPU}
    (text : CallerText linkedText base 590 s) (pc : s.pc = base + 64#64)
    (baseEven : base.toNat % 2 = 0) (permissions : ScopedPermissions scope s.mem)
    (masked : (s.reg 31#5).toNat < 2 ^ 63) (outsideField : PointEncode.prime ≤ guardedOrdinate s)
    (data : ∀ a ∈ dataEvents (rejectStatus :: callerLeave 352) (runRange s),
      a.permitted (runRange s).mem = true ∧ RAMWindow a.span.1 a.span.2)
    (env : MemorySchedule scope.protected) (tick : Nat) (same : BorrowAgreement scope.protected s t)
    (m : Machine) (board : ScalarBoard m) (view : StateAgrees m t) :
    ∃ events next actual,
      OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env tick m t events next actual ∧
      StateAgrees next actual ∧ BorrowAgreement scope.protected (rejectAfterRange s) actual ∧
      SystemRegistersAgree m next ∧ actual.reg 10#5 = 5#64 := by
  have sameStack : s.reg 2#5 = localStack (s.put 2#5 (s.reg 2#5 + 464#64)) := by
    simp [localStack, Crypto.RISCV64.reg_put]
    bv_omega
  obtain ⟨events, path, _, _⟩ := rangeRejectSailPath text pc baseEven permissions masked outsideField data sameStack
  obtain ⟨next, actual, run, agree, protect, sys⟩ := path.schedule env tick t same m board view
  have status := (rejectReturn_effect (runRange s)).2.2.1
  have sameStatus : actual.reg 10#5 = (rejectAfterRange s).reg 10#5 := by
    simp only [CPU.reg, protect.registers]
  exact ⟨events, next, actual, run, agree, protect, sys, sameStatus.trans status⟩

end Crypto.Ed25519.PointDecode.RISCV64
