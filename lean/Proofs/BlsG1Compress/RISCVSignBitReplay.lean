import Proofs.BlsG1Compress.RISCVSignBit
import Proofs.BlsG1Compress.RISCVLeafSail

namespace Crypto.BlsG1Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op Replay decodeChunk)
open Crypto.Kzg.Challenge.RISCV64 (restore_replay)
open Crypto.BlsFp6Mul.RISCV64 (view view_register view_pc view_mem)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

local notation "SignBit" => Crypto.BlsFpSignBit.RISCV64.StandardCall.Invocation
local notation "SignPath" => Crypto.BlsFpSignBit.RISCV64.StandardCall.Path
local notation "signScope" => Crypto.BlsFpSignBit.RISCV64.StandardCall.scope
local notation "signImage" => Crypto.BlsFpSignBit.RISCV64.StandardCall.Image
local notation "signEvents" => Crypto.BlsFpSignBit.RISCV64.StandardCall.events
local notation "signInput" => Crypto.BlsFpSignBit.RISCV64.StandardCall.inputRegion
local notation "signOutput" => Crypto.BlsFpSignBit.RISCV64.StandardCall.outputRegion

structure SignNative {base : Addr} (child : SignBit (Callee.signBit.base base)) (entry : CPU)
    (a b d e f : List (List Access)) (p q r s out : CPU) : Prop where
  original : SignPath child a b d e f
  start : Replay Crypto.BlsFpSignBit.Standard.riscvInstructions (Callee.signBit.base base) entry
    Crypto.BlsFpSignBit.RISCV64.StandardCall.transfer a p
  before : Replay Crypto.BlsFpCanonical.Standard.riscvInstructions
    (Crypto.BlsFpSignBit.RISCV64.StandardCall.canonicalBase (Callee.signBit.base base)) p
    Crypto.BlsFpCanonical.RISCV64.StandardCall.transfer b q
  product : Replay Crypto.BlsFpMul.Standard.riscvInstructions
    (Crypto.BlsFpCanonical.RISCV64.StandardCall.multiplyBase (Crypto.BlsFpSignBit.RISCV64.StandardCall.canonicalBase (Callee.signBit.base base)))
    q Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode d r
  after : Replay Crypto.BlsFpCanonical.Standard.riscvInstructions
    (Crypto.BlsFpSignBit.RISCV64.StandardCall.canonicalBase (Callee.signBit.base base)) r
    Crypto.BlsFpCanonical.RISCV64.StandardCall.afterCall e s
  finish : Replay Crypto.BlsFpSignBit.Standard.riscvInstructions (Callee.signBit.base base) s
    Crypto.BlsFpSignBit.RISCV64.StandardCall.afterCall f out
  projected : Crypto.BlsFpSignBit.RISCV64.StandardCall.finished child = view (signScope (Callee.signBit.base base) entry) out
  frame : ∀ p, ¬(signScope (Callee.signBit.base base) entry).exclusive p → out.mem.cells p = entry.mem.cells p

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem sign_native {base : Addr} {entry : CPU} (child : SignBit (Callee.signBit.base base))
    (project : child.cpu = view (signScope (Callee.signBit.base base) entry) entry) :
    ∃ a b d e f p q r s out, SignNative child entry a b d e f p q r s out := by
  obtain ⟨a, b, d, e, f, path⟩ := child.native_path
  obtain ⟨p, start, ps, fp⟩ := restore_replay path.start entry project
  obtain ⟨q, before, qs, fq⟩ := restore_replay path.child.wrapper p ps
  obtain ⟨r, product, rs, fr⟩ := restore_replay path.child.inner q qs
  obtain ⟨s, after, ss, fs⟩ := restore_replay path.child.tail r rs
  obtain ⟨out, finish, os, fo⟩ := restore_replay path.exit s ss
  exact ⟨a, b, d, e, f, p, q, r, s, out, path, start, before, product, after, finish, os,
    fun p away => (fo p away).trans ((fs p away).trans ((fr p away).trans ((fq p away).trans (fp p away))))⟩

theorem SignNative.context {base : Addr} {c : Invocation base} {child : SignBit (Callee.signBit.base base)}
    {entry p q r s out : CPU} {a b d e f : List (List Access)}
    (run : SignNative child entry a b d e f p q r s out) (ctx : Context c entry) : Context c out :=
  ((((ctx.advancePoly run.start).advancePoly run.before).advancePoly run.product).advancePoly run.after).advancePoly run.finish

theorem SignNative.control {base : Addr} {child : SignBit (Callee.signBit.base base)}
    {entry p q r s out : CPU} {a b d e f : List (List Access)}
    (run : SignNative child entry a b d e f p q r s out)
    (project : child.cpu = view (signScope (Callee.signBit.base base) entry) entry) :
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

theorem SignNative.value {base : Addr} {child : SignBit (Callee.signBit.base base)}
    {entry p q r s out : CPU} {a b d e f : List (List Access)}
    (run : SignNative child entry a b d e f p q r s out)
    (project : child.cpu = view (signScope (Callee.signBit.base base) entry) entry) :
    out.mem.read64 (signOutput entry).base =
      Crypto.BlsFpSignBit.reference (readLimbs entry.mem (signInput entry).base).bytes := by
  obtain ⟨_, product⟩ := run.original.product
  have val := child.signed_word product run.original.result
  rw [run.projected, project] at val
  simpa only [Crypto.BlsFpSignBit.RISCV64.StandardCall.outputRegion, Crypto.BlsFpSignBit.RISCV64.StandardCall.inputRegion,
    view_mem, view_register, read_limbs_view, Crypto.BlsFp6Mul.RISCV64.restricted_read64] using val

theorem sign_valid (r : signImage) :
    (r.bytes.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  cases r with
  | wrapper => decide +kernel
  | child i =>
    cases i
    · exact Crypto.BlsFpCanonical.RISCV64.StandardCall.wrapper_valid
    · exact Crypto.BlsFpMul.RISCV64.StandardCall.operand_forms

theorem sign_certificate (r : signImage) (m : Machine) (i : Nat) (profile : DecodeProfile m)
    (inside : i < r.bytes.length) : ChunkImageDecodeAt polyInstruction decodeChunk r.bytes m i := by
  cases r with
  | wrapper =>
    apply blsfpsignbitstandardDecodeAtStarts m profile
    rw [← Option.some.inj blsfpsignbitstandardDecodeStartsComplete]
    exact List.mem_range.mpr inside
  | child child =>
    cases child
    · exact Crypto.BlsFpCanonical.RISCV64.StandardCall.wrapper_certificate m i profile inside
    · exact Crypto.BlsFpMul.RISCV64.StandardCall.sail_certificate m i profile inside

end Crypto.BlsG1Compress.RISCV64
