import Proofs.Ed25519FePow.RISCV64Code
import Proofs.Ed25519FeMul.RISCV64Native
import Proofs.Ed25519FeMul.RISCV64Result
import Proofs.Ed25519FeMul.RISCV64SailReplay
import Proofs.Ed25519PublicKey.RISCV64SharedText
import Proofs.SHA512Block.RISCV64BlockCoreSail
import Proofs.RISCV64.Generated.SailEd25519FePowSquareCallDecode
import Proofs.RISCV64.Generated.SailEd25519FePowProductCallDecode

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Op Replay CodeGrants checkFragment dataEvents decodeChunk execute loaded)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.SHA512Block.RISCV64 (FrozenRun SegmentAccess frozen_append segment_sail)
open Crypto.RISCV64.SailPort (ChunkPacked ChunkImageDecodeAt DecodeProfile Machine ScalarBoard
  StateAgrees SystemRegistersAgree polyInstruction validPoly)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText forwardEven segmentFromLoadedText)
open Crypto.X25519.Mul.RISCV64 (Grants)
open Crypto.Ed25519.FeMul.RISCV64 (argumentPermutation)

def mulArgs (square : Bool) := if square then squareCall else productCall
def mulArgPC (square : Bool) : Nat := if square then 70 else 104
def mulReturnPC (square : Bool) : Nat := mulArgPC square + 10

def mulEntry (square : Bool) (s : CPU) := execute (mulArgs square) s
def mulOutput (square : Bool) (s : CPU) := execute Crypto.Ed25519.FeMul.RISCV64.program (mulEntry square s)

def leftOffset (square : Bool) : Addr := if square then 32 else 64
def rightOffset (square : Bool) : Addr := if square then 32 else 0
def resultOffset (square : Bool) : Addr := if square then 64 else 32

structure Arguments (square : Bool) (s t : CPU) : Prop where
  left : t.reg 10#5 = s.reg 2#5 + leftOffset square
  right : t.reg 11#5 = s.reg 2#5 + rightOffset square
  result : t.reg 12#5 = s.reg 2#5 + resultOffset square
  stack : t.reg 2#5 = s.reg 2#5
  memory : t.mem = s.mem
  link : t.reg 1#5 = s.pc + 10#64
  pc : t.pc = s.pc + (if square then 330#64 else 296#64)

set_option maxRecDepth 8192 in
theorem mulEntry_arguments (square : Bool) (s : CPU) : Arguments square s (mulEntry square s) := by
  cases square <;> constructor <;>
    simp (config := {decide := true}) [mulEntry, mulArgs, squareCall, productCall, execute, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg,
      leftOffset, rightOffset, resultOffset, BitVec.add_assoc]

theorem mulOutput_exact (square : Bool) (s : CPU) :
    let t := mulOutput square s
    (memoryWords t (s.reg 2#5 + resultOffset square)).bytes =
      Crypto.Ed25519.FeMul.reference (memoryWords s (s.reg 2#5 + leftOffset square)).bytes
        (memoryWords s (s.reg 2#5 + rightOffset square)).bytes ∧
    t.reg 10#5 = 0 ∧ t.reg 2#5 = s.reg 2#5 ∧ t.pc = (s.pc + 10#64) &&& ~~~1#64 := by
  have args := mulEntry_arguments square s
  have values := Crypto.Ed25519.FeMul.RISCV64.output_exact (mulEntry square s)
  have control := Crypto.Ed25519.FeMul.RISCV64.serial_result (mulEntry square s)
  refine ⟨?_, values.2.2, control.2.1.trans args.stack, control.2.2.1.trans (congrArg (· &&& ~~~1#64) args.link)⟩
  simpa only [mulOutput, memoryWords, args.left, args.right, args.result, args.memory] using values.1

def mulChunks (square : Bool) : List (Array UInt8) :=
  if square then (instructions.drop 30).take 4 else (instructions.drop 41).take 4

set_option maxRecDepth 8192 in
theorem mulEntry_segment (square : Bool) (base : Addr) (s : CPU)
    (text : CallerText instructions base 196 s) (pc : s.pc = base + BitVec.ofNat 64 (mulArgPC square))
    (even : base.toNat % 2 = 0) : SegmentAccess (mulChunks square) (mulArgs square) s (mulEntry square s) := by
  cases square
  · have split : instructions.take 41 ++ mulChunks false ++ instructions.drop 45 = instructions := by decide +kernel
    have atPC : s.pc.toNat % 2 = 0 := by rw [pc]; exact forwardEven base 104 even (by decide)
    have empty : dataEvents (mulArgs false) s = [] := rfl
    exact segmentFromLoadedText base (instructions.take 41) (mulChunks false) (instructions.drop 45)
      (mulArgs false) pc atPC (by rw [split]; exact text.loaded) 196 text.ram text.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (fun a h => by rw [empty] at h; exact False.elim (List.not_mem_nil h))
      (fun a h => by rw [empty] at h; exact False.elim (List.not_mem_nil h))
  · have split : instructions.take 30 ++ mulChunks true ++ instructions.drop 34 = instructions := by decide +kernel
    have atPC : s.pc.toNat % 2 = 0 := by rw [pc]; exact forwardEven base 70 even (by decide)
    have empty : dataEvents (mulArgs true) s = [] := rfl
    exact segmentFromLoadedText base (instructions.take 30) (mulChunks true) (instructions.drop 34)
      (mulArgs true) pc atPC (by rw [split]; exact text.loaded) 196 text.ram text.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (fun a h => by rw [empty] at h; exact False.elim (List.not_mem_nil h))
      (fun a h => by rw [empty] at h; exact False.elim (List.not_mem_nil h))

set_option maxRecDepth 8192 in
theorem mulEntry_sail (square : Bool) (s : CPU)
    (access : SegmentAccess (mulChunks square) (mulArgs square) s (mulEntry square s))
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ events actual, FrozenRun 0 m s events actual (mulEntry square s) ∧
      StateAgrees actual (mulEntry square s) ∧ SystemRegistersAgree m actual := by
  have checked : checkFragment (mulChunks square) 0 (mulArgs square) = true := by cases square <;> decide +kernel
  have valid : ((mulChunks square).all fun bytes => (decodeChunk bytes).any validPoly) = true := by
    cases square <;> decide +kernel
  have decode (k : Machine) (n : Nat) (profile : DecodeProfile k) (within : n < (mulChunks square).length) :
      ChunkImageDecodeAt polyInstruction decodeChunk (mulChunks square) k n := by
    cases square
    · apply Crypto.RISCV64.SailPort.ed25519fepowproductcallDecodeAtStarts k profile n
      rw [← Option.some.inj Crypto.RISCV64.SailPort.ed25519fepowproductcallDecodeStartsComplete]
      exact List.mem_range.mpr within
    · apply Crypto.RISCV64.SailPort.ed25519fepowsquarecallDecodeAtStarts k profile n
      rw [← Option.some.inj Crypto.RISCV64.SailPort.ed25519fepowsquarecallDecodeStartsComplete]
      exact List.mem_range.mpr within
  exact segment_sail access checked valid decode board view

theorem mulOutput_replays (square : Bool) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (mulArgPC square))
    (child : loaded Crypto.Ed25519.FeMul.RISCV64.instructions (base + BitVec.ofNat 64 multiplierOffset) (mulEntry square s))
    (childFetch : CodeGrants Crypto.Ed25519.FeMul.RISCV64.instructions (base + BitVec.ofNat 64 multiplierOffset) (mulEntry square s))
    (rights : Grants (execute argumentPermutation (mulEntry square s))) :
    ∃ trace, Replay Crypto.Ed25519.FeMul.RISCV64.instructions (base + BitVec.ofNat 64 multiplierOffset)
      (mulEntry square s) Crypto.Ed25519.FeMul.RISCV64.program trace (mulOutput square s) := by
  have entry := mulEntry_arguments square s
  have here : (mulEntry square s).pc = base + BitVec.ofNat 64 multiplierOffset := by
    rw [entry.pc, pc, BitVec.add_assoc]
    cases square <;> rfl
  exact Crypto.Ed25519.FeMul.RISCV64.native_trace _ here child childFetch rights

theorem mulOutput_sail (square : Bool) (s : CPU)
    (call : SegmentAccess (mulChunks square) (mulArgs square) s (mulEntry square s))
    (child : SegmentAccess Crypto.Ed25519.FeMul.RISCV64.instructions
      Crypto.Ed25519.FeMul.RISCV64.program (mulEntry square s) (mulOutput square s))
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ events actual, FrozenRun 0 m s events actual (mulOutput square s) ∧
      StateAgrees actual (mulOutput square s) ∧ SystemRegistersAgree m actual := by
  obtain ⟨prefixEvents, entry, ranEntry, atEntry, stableEntry⟩ := mulEntry_sail square s call board view
  obtain ⟨childEvents, result, ranChild, atResult, stableResult⟩ :=
    segment_sail child Crypto.Ed25519.FeMul.RISCV64.path_checked Crypto.Ed25519.FeMul.RISCV64.sail_valid
      Crypto.Ed25519.FeMul.RISCV64.sail_decode (board.of_system stableEntry) atEntry
  exact ⟨prefixEvents ++ childEvents, result, frozen_append ranEntry ranChild, atResult, stableEntry.trans stableResult⟩

end Crypto.Ed25519.FePow.RISCV64
