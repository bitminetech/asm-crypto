import Proofs.BlsG2Compress.RISCVToBytes
import Proofs.BlsG2Compress.RISCVLeafSail

namespace Crypto.BlsG2Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op Replay decodeChunk)
open Crypto.Kzg.Challenge.RISCV64 (restore_replay)
open Crypto.BlsFp6Mul.RISCV64 (view view_register view_pc view_mem)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

local notation "ToBytes" => Crypto.BlsFpToBytes.RISCV64.StandardCall.Invocation
local notation "BytePath" => Crypto.BlsFpToBytes.RISCV64.StandardCall.Path
local notation "byteScope" => Crypto.BlsFpToBytes.RISCV64.StandardCall.scope
local notation "byteImage" => Crypto.BlsFpToBytes.RISCV64.StandardCall.Image
local notation "byteEvents" => Crypto.BlsFpToBytes.RISCV64.StandardCall.events
local notation "byteInput" => Crypto.BlsFpToBytes.RISCV64.StandardCall.inputRegion
local notation "byteOutput" => Crypto.BlsFpToBytes.RISCV64.StandardCall.outputRegion

structure BytesNative {base : Addr} (child : ToBytes (Callee.toHigh.base base)) (entry : CPU)
    (a b d e f : List (List Access)) (p q r s out : CPU) : Prop where
  original : BytePath child a b d e f
  start : Replay Crypto.BlsFpToBytes.Standard.riscvInstructions (Callee.toHigh.base base) entry
    Crypto.BlsFpToBytes.RISCV64.StandardCall.transfer a p
  before : Replay Crypto.BlsFpCanonical.Standard.riscvInstructions
    (Crypto.BlsFpToBytes.RISCV64.StandardCall.canonicalBase (Callee.toHigh.base base)) p
    Crypto.BlsFpCanonical.RISCV64.StandardCall.transfer b q
  product : Replay Crypto.BlsFpMul.Standard.riscvInstructions
    (Crypto.BlsFpCanonical.RISCV64.StandardCall.multiplyBase (Crypto.BlsFpToBytes.RISCV64.StandardCall.canonicalBase (Callee.toHigh.base base)))
    q Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode d r
  after : Replay Crypto.BlsFpCanonical.Standard.riscvInstructions
    (Crypto.BlsFpToBytes.RISCV64.StandardCall.canonicalBase (Callee.toHigh.base base)) r
    Crypto.BlsFpCanonical.RISCV64.StandardCall.afterCall e s
  finish : Replay Crypto.BlsFpToBytes.Standard.riscvInstructions (Callee.toHigh.base base) s
    Crypto.BlsFpToBytes.RISCV64.StandardCall.afterCall f out
  projected : Crypto.BlsFpToBytes.RISCV64.StandardCall.finished child = view (byteScope (Callee.toHigh.base base) entry) out
  frame : ∀ p, ¬(byteScope (Callee.toHigh.base base) entry).exclusive p → out.mem.cells p = entry.mem.cells p

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem bytes_native {base : Addr} {entry : CPU} (child : ToBytes (Callee.toHigh.base base))
    (project : child.cpu = view (byteScope (Callee.toHigh.base base) entry) entry) :
    ∃ a b d e f p q r s out, BytesNative child entry a b d e f p q r s out := by
  obtain ⟨a, b, d, e, f, path⟩ := child.native_path
  obtain ⟨p, start, ps, fp⟩ := restore_replay path.start entry project
  obtain ⟨q, before, qs, fq⟩ := restore_replay path.child.wrapper p ps
  obtain ⟨r, product, rs, fr⟩ := restore_replay path.child.inner q qs
  obtain ⟨s, after, ss, fs⟩ := restore_replay path.child.tail r rs
  obtain ⟨out, finish, os, fo⟩ := restore_replay path.exit s ss
  exact ⟨a, b, d, e, f, p, q, r, s, out, path, start, before, product, after, finish, os,
    fun p away => (fo p away).trans ((fs p away).trans ((fr p away).trans ((fq p away).trans (fp p away))))⟩

theorem BytesNative.context {base : Addr} {c : Invocation base} {child : ToBytes (Callee.toHigh.base base)}
    {entry p q r s out : CPU} {a b d e f : List (List Access)}
    (run : BytesNative child entry a b d e f p q r s out) (ctx : Context c entry) : Context c out :=
  ((((ctx.advancePoly run.start).advancePoly run.before).advancePoly run.product).advancePoly run.after).advancePoly run.finish

theorem BytesNative.control {base : Addr} {child : ToBytes (Callee.toHigh.base base)}
    {entry p q r s out : CPU} {a b d e f : List (List Access)}
    (run : BytesNative child entry a b d e f p q r s out)
    (project : child.cpu = view (byteScope (Callee.toHigh.base base) entry) entry) :
    out.pc = entry.reg 1#5 ∧ out.reg 2#5 = entry.reg 2#5 ∧
      (∀ i : Fin 13, out.reg (Crypto.BlsFpCanonical.RISCV64.StandardCall.savedReg i) =
        entry.reg (Crypto.BlsFpCanonical.RISCV64.StandardCall.savedReg i)) ∧
      (∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = entry.reg r) := by
  obtain ⟨_, product⟩ := run.original.product
  have ret := child.return_facts product run.original.result
  have pc := ret.pc
  have sp := ret.sp
  have keep := ret.saved
  have fixed := run.original.fixed
  rw [run.projected, project] at pc sp keep fixed
  exact ⟨pc, sp, keep, fixed⟩

theorem BytesNative.value {base : Addr} {child : ToBytes (Callee.toHigh.base base)}
    {entry p q r s out : CPU} {a b d e f : List (List Access)}
    (run : BytesNative child entry a b d e f p q r s out)
    (project : child.cpu = view (byteScope (Callee.toHigh.base base) entry) entry) :
    (readLimbs out.mem (byteOutput entry).base).bytes.toList =
      Crypto.BlsFpToBytes.reference (readLimbs entry.mem (byteInput entry).base).bytes := by
  have val := child.encoded_bytes run.original.result
  rw [run.projected, project] at val
  simpa only [Crypto.BlsFpToBytes.RISCV64.StandardCall.outputRegion, Crypto.BlsFpToBytes.RISCV64.StandardCall.inputRegion,
    view_mem, view_register, read_limbs_view] using val

theorem bytes_valid (r : byteImage) :
    (r.bytes.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  cases r with
  | wrapper => decide +kernel
  | child i =>
    cases i
    · exact Crypto.BlsFpCanonical.RISCV64.StandardCall.wrapper_valid
    · exact Crypto.BlsFpMul.RISCV64.StandardCall.operand_forms

theorem bytes_certificate (r : byteImage) (m : Machine) (i : Nat) (profile : DecodeProfile m)
    (inside : i < r.bytes.length) : ChunkImageDecodeAt polyInstruction decodeChunk r.bytes m i := by
  cases r with
  | wrapper =>
    apply blsfptobytesstandardDecodeAtStarts m profile
    rw [← Option.some.inj blsfptobytesstandardDecodeStartsComplete]
    exact List.mem_range.mpr inside
  | child child =>
    cases child
    · exact Crypto.BlsFpCanonical.RISCV64.StandardCall.wrapper_certificate m i profile inside
    · exact Crypto.BlsFpMul.RISCV64.StandardCall.sail_certificate m i profile inside

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem BytesNative.retire {base : Addr} {c : Invocation base} {child : ToBytes (Callee.toHigh.base base)}
    {entry p q r s out current : CPU} {a b d e f : List (List Access)}
    (run : BytesNative child entry a b d e f p q r s out) (ctx : Context c entry)
    (env : c.Environment) (tick : Nat) (same : BorrowAgreement (scope base c.cpu).protected entry current)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine current) :
    ∃ m final, PolySailRun env.schedule tick machine current (byteEvents a b d e f) m final ∧
      StateAgrees m final ∧ SystemRegistersAgree machine m ∧ BorrowAgreement (scope base c.cpu).protected out final := by
  let wrapper : byteImage := .wrapper
  let canonical : byteImage := .child .canonical
  let multiply : byteImage := .child .multiply
  obtain ⟨m₁, s₁, n₁, view₁, sys₁, rel₁⟩ := leaf_retire (.toBytes wrapper) run.start ctx env tick same
    (bytes_valid wrapper) (bytes_certificate wrapper) board state
  have ctx₁ := ctx.advancePoly run.start
  obtain ⟨m₂, s₂, n₂, view₂, sys₂, rel₂⟩ := leaf_retire (.toBytes canonical) run.before ctx₁ env
    (tick + a.length) rel₁ (bytes_valid canonical) (bytes_certificate canonical) (board.of_system sys₁) view₁
  have ctx₂ := ctx₁.advancePoly run.before
  obtain ⟨m₃, s₃, n₃, view₃, sys₃, rel₃⟩ := leaf_retire (.toBytes multiply) run.product ctx₂ env
    (tick + a.length + b.length) rel₂ (bytes_valid multiply) (bytes_certificate multiply) (board.of_system (sys₁.trans sys₂)) view₂
  have ctx₃ := ctx₂.advancePoly run.product
  obtain ⟨m₄, s₄, n₄, view₄, sys₄, rel₄⟩ := leaf_retire (.toBytes canonical) run.after ctx₃ env
    (tick + a.length + b.length + d.length) rel₃ (bytes_valid canonical) (bytes_certificate canonical)
    (board.of_system (sys₁.trans (sys₂.trans sys₃))) view₃
  have ctx₄ := ctx₃.advancePoly run.after
  obtain ⟨m₅, s₅, n₅, view₅, sys₅, rel₅⟩ := leaf_retire (.toBytes wrapper) run.finish ctx₄ env
    (tick + a.length + b.length + d.length + e.length) rel₄ (bytes_valid wrapper) (bytes_certificate wrapper)
    (board.of_system (sys₁.trans (sys₂.trans (sys₃.trans sys₄)))) view₄
  have throughPair := n₁.append n₂
  have throughMul := throughPair.append (by simpa only [List.length_append, Nat.add_assoc] using n₃)
  have throughCanonical := throughMul.append (by simpa only [List.length_append, Nat.add_assoc] using n₄)
  have complete := throughCanonical.append (by simpa only [List.length_append, Nat.add_assoc] using n₅)
  exact ⟨m₅, s₅, complete, view₅, sys₁.trans (sys₂.trans (sys₃.trans (sys₄.trans sys₅))), rel₅⟩

end Crypto.BlsG2Compress.RISCV64
