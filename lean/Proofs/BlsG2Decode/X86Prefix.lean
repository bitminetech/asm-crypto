import Proofs.BlsG2Decode.X86Parser

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG2Decode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG2InSubgroup.X86_64 (Included)
open Crypto.BlsG2Uncompress.X86_64 (callerInput callerLink linkedCode linkedLiteral callerScope)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG2Uncompress.X86_64 (CallerPublic)
open Crypto.BlsG2Double (readPoint)

structure SamePublic (a b : Cpu) : Prop where
  stack : a.regs.get .rsp = b.regs.get .rsp
  input : a.regs.get .rdi = b.regs.get .rdi
  output : a.regs.get .rsi = b.regs.get .rsi
  returnTarget : a.mem.readSize .q (a.regs.get .rsp) = b.mem.readSize .q (b.regs.get .rsp)
  bytes : callerEncoded a = callerEncoded b

structure Parsed (adx : Bool) (base : Val) (rights : Authority) (s t : Cpu) (events : List Event) : Prop where
  run : Walk adx base rights (scope adx base s) s events t
  shared : ∀ p, (scope adx base s).shared p → t.mem.read p = s.mem.read p
  pc : t.rip = base + (if (BlsG2Uncompress.reference (callerEncoded s)).isSome then 41#64 else 608#64)
  stack : t.regs.get .rsp = s.regs.get .rsp - 360#64
  dst : t.regs.get .rbp = s.regs.get .rsi
  live : t.ms = none
  slots : KeptSlots s t
  output : ∀ p, (callerOutput s).Contains p → t.mem.read p = s.mem.read p
  point : ∀ point, BlsG2Uncompress.reference (callerEncoded s) = some point →
    readPoint (byteView t.mem) (pointSlot s).base = point

private theorem parser_route {adx base rights s z t launchEs parseEs}
    (res : Boundary adx base rights s)
    (launch : LinkedReplay (wrapperFamily adx base) rights s launchEs z)
    (entered : ParserEntered base s z)
    (room : BlsG2Uncompress.X86_64.CallerResources adx (parserBase base) rights z)
    (parsed : BlsG2Uncompress.X86_64.Serial adx (parserBase base) rights z parseEs t) :
    Parsed adx base rights s (execute [statusTest, statusBranch] t)
      ((launchEs ++ parseEs) ++ statusEvents (base + 32#64)) := by
  have view := parser_view res entered launch
  have parserPc : t.rip = base + 32#64 := parsed.result.abi.returnPC.trans view.link
  have path := (res.walk launch).append
    (Walk.parser (parser_included entered (writable_valid res.wrapper.extent)) room parsed)
  have bytes := parser_bytes res view
  have framed : ParserFrame z t :=
    ⟨fun p work output => parsed.run.keeps_unwritable p (fun w => w.2.elim work output)⟩
  have same (p : Val) (held : (scope adx base s).shared p) : t.mem.read p = s.mem.read p :=
    (parsed.run.keeps_unwritable p (fun w => res.readonly _ held w.1)).trans (view.shared p held)
  obtain ⟨branch, effect⟩ := status_path parserPc (res.loaded same)
    res.wrapper.code parsed.result.abi.live res.wrapper.reject
  rw [parserPc] at branch
  refine ⟨path.append (res.walk branch), (fun p h => by rw [effect.memory]; exact same p h),
    ?_, ?_, ?_, effect.live,
    (parser_leave_saved res.wrapper entered framed).relay (fun p _ => congrArg (fun m : Mem => m.read p) effect.memory),
    ?_, ?_⟩
  · rw [effect.pc, parserPc]
    have value := parsed.result.value
    rw [bytes] at value
    cases h : BlsG2Uncompress.reference (callerEncoded s) with
    | none =>
      rw [h] at value
      simp [value.1, BitVec.add_assoc]
    | some point =>
      rw [h] at value
      simp [value.1, BitVec.add_assoc]
  · rw [effect.registers]
    rw [parsed.result.abi.stack, entered.stack]; bv_omega
  · rw [effect.registers]
    exact (parsed.result.abi.saved (1 : Fin 6)).trans entered.savedOutput
  · intro p hp
    rw [effect.memory]
    exact parser_leave_output res.wrapper res.output entered framed p hp
  · intro point ref
    have value := parsed.result.value
    rw [bytes, ref] at value
    rw [effect.memory, ← entered.scratch]
    exact value.2

theorem paired_parser {adx base ra rb a b}
    (left : Boundary adx base ra a) (right : Boundary adx base rb b)
    (parserA : ParserStatic adx base ra a) (parserB : ParserStatic adx base rb b)
    (same : SamePublic a b) :
    ∃ es x y, Parsed adx base ra a x es ∧ Parsed adx base rb b y es ∧
      es.length ≤ BlsG2Uncompress.X86_64.instructionBound adx + 13 := by
  obtain ⟨u, frontA, entryA⟩ := launch_parser left.wrapper
  obtain ⟨v, frontB, entryB⟩ := launch_parser right.wrapper
  have va := parser_view left entryA frontA
  have vb := parser_view right entryB frontB
  have ua := parser_admission left parserA entryA va
  have ub := parser_admission right parserB entryB vb
  have publicBytesA := parser_bytes left va
  have publicBytesB := parser_bytes right vb
  have sameChild : CallerPublic u v :=
    ⟨by rw [entryA.stack, entryB.stack, same.stack], by rw [entryA.input, entryB.input, same.input],
      by rw [entryA.scratch, entryB.scratch]; simp [pointSlot, same.stack],
      publicBytesA.trans (same.bytes.trans publicBytesB.symm)⟩
  obtain ⟨es, x, y, count, pa, pb⟩ := BlsG2Uncompress.X86_64.serial_paired ua ub sameChild
  have leftDone := parser_route left frontA entryA ua pa
  have rightDone := parser_route right frontB entryB ub pb
  rw [← same.stack] at rightDone
  exact ⟨_,_,_,leftDone,rightDone,by
    simp only [List.length_append]
    have h : (parserEntryEvents base (a.regs.get .rsp)).length = 11 := by rfl
    rw [h]
    change 11 + es.length + 2 ≤ _
    omega⟩

#print axioms paired_parser

end Crypto.BlsG2Decode.X86_64
