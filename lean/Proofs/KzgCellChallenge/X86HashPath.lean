import Proofs.KzgCellChallenge.X86HashLoaded
import Proofs.KzgCellChallenge.X86CallArguments
import Proofs.KzgCellChallenge.X86DigestEntry
import Proofs.KzgChallenge.HashDigest

set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event NativeSerial byteView sha256_native_serial)
open Crypto.HMACSHA256.X86_64 (establish_sha_entry store64_outside)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside copy_offset_distance)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.Challenge (digest_matches)

structure TranscriptReady {image : Image} {base : Val} (c : Invocation image base) (s : Cpu) : Prop where
  output : TranscriptOutput (byteView s.mem) (c.cpu.regs.get .rdx) c.args
  pc : s.rip = base + 259#64
  work : s.regs.get .r12 = c.cpu.regs.get .rdx
  result : s.regs.get .rbx = c.cpu.regs.get .rdi
  digest : s.regs.get .rdi = (c.args.digest (c.cpu.regs.get .rdx)).base
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 56#64
  live : s.ms = none
  df : s.flags.df = false
  outside : ∀ p, ¬(c.args.work (c.cpu.regs.get .rdx)).Contains p →
    s.mem.read p = (framed c.cpu).mem.read p

theorem push_frame {image : Image} {base : Val} (c : Invocation image base) (hash : Bool) (args : Cpu)
    (stack : args.regs.get .rsp = c.cpu.regs.get .rsp - 56#64) (p : Val)
    (away : ¬(nestedStack c.cpu).Contains p) :
    (called image base hash args).mem.read p = args.mem.read p := by
  have sf : frame c.cpu ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) :=
    by simp [exclusive]
  have valid := c.geometry.valid _ (List.mem_append_right _ sf)
  have nested := regionSlice_valid (frame c.cpu) 0 512 valid (by change 512 ≤ 568; decide)
  have far := caller_outside_delta (nestedStack c.cpu) nested p away
  change 512 ≤ (p - ((frame c.cpu).base + BitVec.ofNat 64 0)).toNat at far
  simp only [BitVec.add_zero] at far
  have slot : args.regs.get .rsp - 8#64 = (frame c.cpu).base + BitVec.ofNat 64 504 := by
    change args.regs.get .rsp - 8#64 = c.cpu.regs.get .rsp - 568#64 + BitVec.ofNat 64 504
    rw [stack]
    bv_omega
  rw [(call_registers image base hash args).2.2.1]
  apply store64_outside
  rw [slot, copy_offset_distance _ _ _ (by omega)]
  omega

theorem nested_inside {image : Image} {base : Val} (c : Invocation image base) (p : Val)
    (hit : (nestedStack c.cpu).Contains p) : (frame c.cpu).Contains p := by
  have sf : frame c.cpu ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) :=
    by simp [exclusive]
  exact regionSlice_inside _ _ _ (c.geometry.valid _ (List.mem_append_right _ sf)) (by change 512 ≤ 568; decide) p hit

structure NativeHashLinked {image : Image} {base : Val} (c : Invocation image base) (s inner out : Cpu)
    (edge sha : List Event) : Prop where
  branch : LinkedReplay (family image base) c.authority s edge inner
  shape : edge = eventsFor (callMoves true) s ++ callEvents image true (callPrepared true s)
  link : inner.mem.readSize .q (inner.regs.get .rsp) = base + 273#64
  abi : HashABI c.args c.cpu inner
  path : NativeSerial (callTarget image base true) inner out c.args.sha (c.args.input 0).bytes c.authority sha
  digest : digestAt (byteView out.mem) (c.args.digest (c.cpu.regs.get .rdx)).base =
    (Crypto.Reference.sha256 c.args.sha).2
  returned : out.rip = base + 273#64
  result : out.regs.get .rbx = c.cpu.regs.get .rdi
  cursor : out.regs.get .r13 = (c.args.digest (c.cpu.regs.get .rdx)).base
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp - 56#64

  frame : ∀ p, ¬(c.args.work (c.cpu.regs.get .rdx)).Contains p → ¬(nestedStack c.cpu).Contains p →
    out.mem.read p = (framed c.cpu).mem.read p

theorem linked_hash {image : Image} {base : Val} {c : Invocation image base} {s : Cpu}
    (ready : TranscriptReady c s) {before : List Event}
    (prior : LinkedReplay (family image base) c.authority c.cpu before s) :
    ∃ inner out edge sha, NativeHashLinked c s inner out edge sha := by
  let args := callPrepared true s
  let inner := called image base true args
  obtain ⟨moveTrace, moves, shape⟩ := prepared_call c true ready.pc ready.live
    (prior.keeps_code c.wrapper_authority c.loaded)
  have moved : args = {s with regs := callBank true s, rip := s.rip + 9#64} :=
    call_prepared_effect true s ready.live
  have atEdge : args.rip = base + 268#64 := by
    rw [moved, ready.pc, BitVec.add_assoc]
    rfl
  have stack : args.regs.get .rsp = c.cpu.regs.get .rsp - 56#64 := by
    rw [moved]
    simpa [callBank, Regs.get_set_ne] using ready.stack
  have alive : args.ms = none := congrArg Cpu.ms moved |>.trans ready.live
  have memory : args.mem = s.mem := by rw [moved]
  have text := c.wrapper_authority
  have branch := edge_path c true args atEdge stack alive ((prior.append moves).keeps_code text c.loaded)
  have linked := moves.append branch
  have registers := call_registers image base true args
  have abi : HashABI c.args c.cpu inner := by
    refine ⟨?_, ?_, ?_⟩
    · rw [registers.2.1 .rdi (by decide), moved]
      simpa [callBank, Regs.get_set_ne, Regs.get_set_same] using ready.work
    · rw [registers.2.1 .rsi (by decide), moved]
      simpa [callBank, Regs.get_set_same] using ready.digest
    · rw [registers.1, stack, BitVec.sub_sub]
      rfl
  have ret : inner.mem.readSize .q (inner.regs.get .rsp) = base + 273#64 := by
    rw [show inner.mem.readSize .q (inner.regs.get .rsp) = args.rip + 5#64 from return_slot image base true args,
      atEdge, BitVec.add_assoc]
    rfl
  have validRet : canonical (inner.mem.readSize .q (inner.regs.get .rsp)) = true := by
    rw [ret]
    exact canonical_text c (off := 273) (by decide)
  have encoded := encoded_push c ready.output.encoded memory stack
  have grant := hash_resources c inner abi (hash_loaded c (prior.append linked))
  have entry := establish_sha_entry c.args.sha_layout (Nat.le_refl _) (c.args.extent_lt c.geometry.shaLength)
    c.geometry.shaLength (abi.input.symm ▸ encoded) grant registers.2.2.2.1
    (registers.2.2.2.2.trans alive) validRet
  obtain ⟨out, run⟩ := sha256_native_serial entry
  have result : inner.regs.get .rbx = c.cpu.regs.get .rdi := by
    rw [registers.2.1 .rbx (by decide), moved]
    simpa [callBank, Regs.get_set_ne] using ready.result
  have cursor : inner.regs.get .r13 = (c.args.digest (c.cpu.regs.get .rdx)).base := by
    rw [registers.2.1 .r13 (by decide), moved]
    simpa [callBank, Regs.get_set_ne, Regs.get_set_same] using ready.digest
  have outStack : out.regs.get .rsp = c.cpu.regs.get .rsp - 56#64 := by
    rw [run.result.stack, abi.stack]
    bv_omega
  have digest := digest_matches _ _ _ run.result.digest
  rw [abi.output] at digest
  refine ⟨inner, out, _, _, linked, by rw [shape], ret, abi, run, digest, run.result.pc.trans ret,
    (run.result.saved 0).trans result, (run.result.saved 3).trans cursor, outStack, ?_⟩
  intro p noWork noStack
  have noOut : ¬(Crypto.X86_64.outputRegion inner).Contains p := by
    have output : Crypto.X86_64.outputRegion inner = c.args.digest (c.cpu.regs.get .rdx) :=
      congrArg (fun pos : Val => (⟨pos, 32⟩ : Region)) abi.output
    rw [output]
    exact fun hit => noWork (digest_inside (work_valid c) p hit)
  have noChildStack : ¬(Crypto.X86_64.stackRegion inner).Contains p := by
    have eq : Crypto.X86_64.stackRegion inner = nestedStack c.cpu := by
      change (⟨inner.regs.get .rsp - 504#64, 512⟩ : Region) =
        ⟨c.cpu.regs.get .rsp - 568#64 + 0#64, 512⟩
      rw [abi.stack, BitVec.sub_sub, BitVec.add_zero]
      rfl
    exact fun hit => noStack (eq ▸ hit)
  exact (run.result.frame p noOut noChildStack).trans ((push_frame c true args stack p noStack).trans
    ((congrArg (fun m => m.read p) memory).trans (ready.outside p noWork)))

end Crypto.Kzg.CellChallenge.X86_64
