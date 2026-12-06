import Proofs.KzgCellChallenge.ARMChildTrace
import Proofs.HMACSHA256.ARM64StraightTrace
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State Reg Instr)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (runRange rangeEvents decodedEvents rangeDependenciesWithin range_agree_on
  decodedEvents_append saveCode save_code_events frameEnterEvents)
open Crypto.Poly1305.ARM64 (run_append)

theorem straight_public {image : Image} {off count : Nat} {code : List Instr}
    {publicRegs : List Reg} {s t : State}
    (exactCode : Crypto.HMACSHA256.ARM64.decodeRange (routine image) off count = some code)
    (check : rangeDependenciesWithin (routine image) off count publicRegs [] = true)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (registers : RegistersAgree publicRegs s t)
    (left : (runDecoded code s).status = .Running) (right : (runDecoded code t).status = .Running) :
    decodedEvents code s = decodedEvents code t := by
  have serial (u : State) : runRange (routine image) off count u = some (runDecoded code u) := by
    simp [runRange, exactCode]
  have publicTrace := (range_agree_on check (serial s) (serial t) left right pc sp registers).1
  simpa only [rangeEvents, exactCode, Option.getD_some] using publicTrace

private theorem align_mask (s : Word) (align : s.toNat % 16 = 0) : s &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  change (s &&& 15#64).toNat = 0
  rw [BitVec.toNat_and, show (15#64 : Word).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact align

theorem frame_trace {image : Image} {base : Word} (c : Invocation image base) :
    decodedEvents (saveCode 96#64) c.cpu = frameEnterEvents c.cpu.pc c.cpu.sp 96#64 := by
  have aligned : c.cpu.spAligned = true := by simp [Arm64.State.spAligned, align_mask _ c.stackAligned]
  have stack := Crypto.HMACSHA256.stackRegion_aligned c.cpu.sp 96 c.stackAligned
    (by decide) (Nat.le_trans (by decide : 96 ≤ 512) c.stackAvailable)
  have save (i : Fin 12) : c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    have granted := c.write_exclusive (r := frame c.cpu) (by simp [exclusive]) (416 + 8 * i.val) 8
      (by change _ ≤ 512; have := i.isLt; omega)
    have displacement : (frame c.cpu).base + 416#64 = c.cpu.sp - 96#64 := by
      change c.cpu.sp - 512#64 + 416#64 = _
      bv_omega
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 416 = 416#64 from rfl, displacement] at granted
    exact granted
  exact save_code_events _ _ aligned (align_mask _ stack) save

theorem prepare_public {image : Image} {base : Word} {a b : Invocation image base}
    (same : SamePublic a b) : decodedEvents prepare a.cpu = decodedEvents prepare b.cpu := by
  let la := framed a.cpu
  let lb := framed b.cpu
  let ma := runDecoded metadata la
  let mb := runDecoded metadata lb
  have startPC : a.cpu.pc = b.cpu.pc := a.pc.trans b.pc.symm
  have pcs : la.pc = lb.pc := by
    change a.cpu.pc + 28#64 = b.cpu.pc + 28#64
    rw [startPC]
  have sameSP : la.sp = lb.sp := by
    change a.cpu.sp - 96#64 = b.cpu.sp - 96#64
    rw [same.stack]
  have left := writes_metadata la (metadata_ready a)
  have right := writes_metadata lb (metadata_ready b)
  have obligations : RegistersAgree [.x1, .x2] la lb := by
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · change a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1
      rw [a.requestAddress, b.requestAddress, same.request]
    · exact same.work
  have metaTrace := straight_public (image := image) (off := 28) (count := 14)
    (by cases image <;> decide +kernel) (by cases image <;> decide +kernel) pcs sameSP obligations
    (left.status.trans a.running) (right.status.trans b.running)
  have prepA := writes_domain ma (domain_ready a)
  have prepB := writes_domain mb (domain_ready b)
  have pool := straight_public (image := image) (off := 84) (count := 11) (publicRegs := [.x21])
    (by cases image <;> decide +kernel) (by cases image <;> decide +kernel)
    (left.pc.trans ((congrArg (· + 56#64) pcs).trans right.pc.symm))
    (left.stack.trans (sameSP.trans right.stack.symm)) (by
      intro r onlyWork
      have equal : r = .x21 := by simpa using onlyWork
      subst r
      exact left.work.trans (same.work.trans right.work.symm))
    (prepA.status.trans (left.status.trans a.running)) (prepB.status.trans (right.status.trans b.running))
  have metaEvents : decodedEvents metadata (framed a.cpu) = decodedEvents metadata (framed b.cpu) := metaTrace
  have poolEvents : decodedEvents domain (runDecoded metadata (framed a.cpu)) =
      decodedEvents domain (runDecoded metadata (framed b.cpu)) := pool
  simp only [prepare, decodedEvents_append, run_append, frame_effect a, frame_effect b,
    frame_trace a, frame_trace b, metaEvents, poolEvents, startPC, same.stack]

theorem guard_public (loop : Loop) (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (index : s.readReg64 .x25 = t.readReg64 .x25)
    (limit : s.readReg64 loop.limit = t.readReg64 loop.limit) :
    decodedEvents (test loop) s = decodedEvents (test loop) t := by
  have resultS := loop_test loop s
  have resultT := loop_test loop t
  have finalPC : (runDecoded (test loop) s).pc = (runDecoded (test loop) t).pc := by
    rw [resultS.1, resultT.1, pc, index, limit]
  have lastSP : (runDecoded (test loop) s).sp = (runDecoded (test loop) t).sp :=
    resultS.2.2.2.1.trans (sp.trans resultT.2.2.2.1.symm)
  have trace (u : State) :
      decodedEvents (test loop) u =
        [⟨u.pc, u.pc + 4#64, u.sp, u.sp, []⟩,
         ⟨u.pc + 4#64, (runDecoded (test loop) u).pc, u.sp, (runDecoded (test loop) u).sp, []⟩] := by
    cases loop <;> rfl
  rw [trace, trace, pc, sp, finalPC, lastSP]

end Crypto.Kzg.CellChallenge.ARM64
