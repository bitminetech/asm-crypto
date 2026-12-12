import Proofs.BlsKeyValidatePoint.X86Completion

set_option maxRecDepth 24000
set_option maxHeartbeats 6500000

namespace Crypto.BlsKeyValidatePoint.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Uncompress.X86_64 (callerEncoded callerOutput CallerPublic)
open Crypto.BlsG1Double (readPoint)

structure SamePublic (a b : Cpu) : Prop where
  stack : a.regs.get .rsp = b.regs.get .rsp
  input : a.regs.get .rdi = b.regs.get .rdi
  output : a.regs.get .rsi = b.regs.get .rsi
  returnTarget : a.mem.readSize .q (a.regs.get .rsp) = b.mem.readSize .q (b.regs.get .rsp)
  bytes : callerEncoded a = callerEncoded b

structure Parsed (adx : Bool) (base : Val) (rights : Authority) (s t : Cpu) (events : List Event) : Prop where
  run : LinkedReplay (family adx base) rights s events t
  pc : t.rip = base + (if (BlsG1Uncompress.reference (callerEncoded s)).isSome then 41#64 else 414#64)
  stack : t.regs.get .rsp = s.regs.get .rsp - 216#64
  dst : t.regs.get .rbp = s.regs.get .rsi
  live : t.ms = none
  slots : KeptSlots s t
  output : ∀ p, (callerOutput s).Contains p → t.mem.read p = s.mem.read p
  point : ∀ point, BlsG1Uncompress.reference (callerEncoded s) = some point →
    readPoint (byteView t.mem) (pointSlot s).base = point

private theorem parser_route {adx base rights s z t launchEs parseEs}
    (res : Resources adx base rights s)
    (launch : LinkedReplay (family adx base) rights s launchEs z)
    (entered : ParserEntered base s z)
    (parsed : ParseReturn adx base rights z t parseEs) :
    Parsed adx base rights s (execute [statusTest, statusBranch] t)
      ((launchEs ++ parseEs) ++ statusEvents (base + 32#64)) := by
  have parserPc := parsed_return_pc entered parsed
  have path := launch.append parsed.run
  have bytes := parser_public_bytes res.parser entered launch res.inputReadonly
  obtain ⟨branch, effect⟩ := status_path parserPc
    (path.keeps_code ⟨res.wrapper.code.code, res.wrapper.code.separate⟩ res.wrapper.loaded)
    res.wrapper.code parsed.result.abi.live res.wrapper.reject
  rw [parserPc] at branch
  refine ⟨path.append branch, ?_, ?_, ?_, effect.live,
    (parser_leave_saved res.wrapper entered parsed).relay (fun p _ => congrArg (fun m : Mem => m.read p) effect.memory),
    ?_, ?_⟩
  · rw [effect.pc, parserPc]
    have value := parsed.result.value
    rw [bytes] at value
    cases h : BlsG1Uncompress.reference (callerEncoded s) with
    | none =>
      rw [h] at value
      simp [value.1, BitVec.add_assoc]
    | some point =>
      rw [h] at value
      simp [value.1, BitVec.add_assoc]
  · rw [effect.registers]
    exact parsed_return_sp entered parsed
  · rw [effect.registers]
    exact parsed_return_dst entered parsed
  · intro p hp
    rw [effect.memory]
    exact parser_leave_output res.wrapper res.output entered parsed p hp
  · intro point ref
    have value := parsed.result.value
    rw [bytes, ref] at value
    rw [effect.memory, ← entered.scratch]
    exact value.2

theorem paired_parser {adx base ra rb a b}
    (left : Resources adx base ra a) (right : Resources adx base rb b) (same : SamePublic a b) :
    ∃ es x y, Parsed adx base ra a x es ∧ Parsed adx base rb b y es ∧
      es.length ≤ BlsG1Uncompress.X86_64.instructionBound + 13 := by
  obtain ⟨u, frontA, entryA⟩ := launch_parser left.wrapper
  obtain ⟨v, frontB, entryB⟩ := launch_parser right.wrapper
  have ua := parser_admission left.wrapper left.parser frontA entryA
  have vb := parser_admission right.wrapper right.parser frontB entryB
  have publicBytesA := parser_public_bytes left.parser entryA frontA left.inputReadonly
  have publicBytesB := parser_public_bytes right.parser entryB frontB right.inputReadonly
  have sameChild : CallerPublic u v :=
    ⟨by rw [entryA.stack, entryB.stack, same.stack], by rw [entryA.input, entryB.input, same.input],
      by rw [entryA.scratch, entryB.scratch]; simp [pointSlot, same.stack],
      publicBytesA.trans (same.bytes.trans publicBytesB.symm)⟩
  obtain ⟨es, x, y, pa, pb, count⟩ := parser_return_pair ua vb sameChild
  have leftDone := parser_route left frontA entryA pa
  have rightDone := parser_route right frontB entryB pb
  rw [← same.stack] at rightDone
  exact ⟨_,_,_,leftDone,rightDone,by
    simp only [List.length_append]
    have h : (parserEntryEvents base (a.regs.get .rsp)).length = 11 := by rfl
    rw [h]
    change 11 + es.length + 2 ≤ _
    omega⟩

end Crypto.BlsKeyValidatePoint.X86_64
