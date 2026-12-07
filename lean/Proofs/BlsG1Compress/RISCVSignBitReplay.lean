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

local notation "SignBit" => Crypto.BlsFpSignBit.RISCV64.Invocation
local notation "SignPath" => Crypto.BlsFpSignBit.RISCV64.Path
local notation "signScope" => Crypto.BlsFpSignBit.RISCV64.scope
local notation "signImage" => Crypto.BlsFpSignBit.RISCV64.Image
local notation "signEvents" => Crypto.BlsFpSignBit.RISCV64.events
local notation "signInput" => Crypto.BlsFpSignBit.RISCV64.inputRegion
local notation "signOutput" => Crypto.BlsFpSignBit.RISCV64.outputRegion

structure SignNative {base : Addr} (child : SignBit (Callee.signBit.base base)) (entry : CPU)
    (a b d e f : List (List Access)) (p q r s out : CPU) : Prop where
  original : SignPath child a b d e f
  start : Replay Crypto.BlsFpSignBit.riscvInstructions (Callee.signBit.base base) entry
    Crypto.BlsFpSignBit.RISCV64.transfer a p
  before : Replay Crypto.BlsFpCanonical.riscvInstructions
    (Crypto.BlsFpSignBit.RISCV64.canonicalBase (Callee.signBit.base base)) p
    Crypto.BlsFpCanonical.RISCV64.transfer b q
  product : Replay Crypto.BlsFpMul.riscvInstructions
    (Crypto.BlsFpCanonical.RISCV64.multiplyBase (Crypto.BlsFpSignBit.RISCV64.canonicalBase (Callee.signBit.base base)))
    q Crypto.BlsFpMul.RISCV64.code d r
  after : Replay Crypto.BlsFpCanonical.riscvInstructions
    (Crypto.BlsFpSignBit.RISCV64.canonicalBase (Callee.signBit.base base)) r
    Crypto.BlsFpCanonical.RISCV64.afterCall e s
  finish : Replay Crypto.BlsFpSignBit.riscvInstructions (Callee.signBit.base base) s
    Crypto.BlsFpSignBit.RISCV64.afterCall f out
  projected : Crypto.BlsFpSignBit.RISCV64.finished child = view (signScope (Callee.signBit.base base) entry) out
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
      (∀ i : Fin 13, out.reg (Crypto.BlsFpCanonical.RISCV64.savedReg i) =
        entry.reg (Crypto.BlsFpCanonical.RISCV64.savedReg i)) ∧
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
  simpa only [Crypto.BlsFpSignBit.RISCV64.outputRegion, Crypto.BlsFpSignBit.RISCV64.inputRegion,
    view_mem, view_register, read_limbs_view, Crypto.BlsFp6Mul.RISCV64.restricted_read64] using val

private theorem sign_valid (r : signImage) :
    (r.bytes.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  cases r with
  | wrapper => decide +kernel
  | child i =>
    cases i
    · exact Crypto.BlsFpCanonical.RISCV64.wrapper_valid
    · exact Crypto.BlsFpMul.RISCV64.operand_forms

private theorem sign_certificate (r : signImage) (m : Machine) (i : Nat) (profile : DecodeProfile m)
    (inside : i < r.bytes.length) : ChunkImageDecodeAt polyInstruction decodeChunk r.bytes m i := by
  cases r with
  | wrapper =>
    apply blsfpsignbitDecodeAtStarts m profile
    rw [← Option.some.inj blsfpsignbitDecodeStartsComplete]
    exact List.mem_range.mpr inside
  | child child =>
    cases child
    · exact Crypto.BlsFpCanonical.RISCV64.wrapper_certificate m i profile inside
    · exact Crypto.BlsFpMul.RISCV64.sail_certificate m i profile inside

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem SignNative.retire {base : Addr} {c : Invocation base} {child : SignBit (Callee.signBit.base base)}
    {entry p q r s out current : CPU} {a b d e f : List (List Access)}
    (run : SignNative child entry a b d e f p q r s out) (ctx : Context c entry)
    (env : c.Environment) (tick : Nat) (same : BorrowAgreement (scope base c.cpu).protected entry current)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine current) :
    ∃ m final, PolySailRun env.schedule tick machine current (signEvents a b d e f) m final ∧
      StateAgrees m final ∧ SystemRegistersAgree machine m ∧ BorrowAgreement (scope base c.cpu).protected out final := by
  let wrapper : signImage := .wrapper
  let canonical : signImage := .child .canonical
  let multiply : signImage := .child .multiply
  obtain ⟨m₁, s₁, n₁, view₁, sys₁, rel₁⟩ := leaf_retire (.signBit wrapper) run.start ctx env tick same
    (sign_valid wrapper) (sign_certificate wrapper) board state
  have ctx₁ := ctx.advancePoly run.start
  obtain ⟨m₂, s₂, n₂, view₂, sys₂, rel₂⟩ := leaf_retire (.signBit canonical) run.before ctx₁ env
    (tick + a.length) rel₁ (sign_valid canonical) (sign_certificate canonical) (board.of_system sys₁) view₁
  have ctx₂ := ctx₁.advancePoly run.before
  obtain ⟨m₃, s₃, n₃, view₃, sys₃, rel₃⟩ := leaf_retire (.signBit multiply) run.product ctx₂ env
    (tick + a.length + b.length) rel₂ (sign_valid multiply) (sign_certificate multiply) (board.of_system (sys₁.trans sys₂)) view₂
  have ctx₃ := ctx₂.advancePoly run.product
  obtain ⟨m₄, s₄, n₄, view₄, sys₄, rel₄⟩ := leaf_retire (.signBit canonical) run.after ctx₃ env
    (tick + a.length + b.length + d.length) rel₃ (sign_valid canonical) (sign_certificate canonical)
    (board.of_system (sys₁.trans (sys₂.trans sys₃))) view₃
  have ctx₄ := ctx₃.advancePoly run.after
  obtain ⟨m₅, s₅, n₅, view₅, sys₅, rel₅⟩ := leaf_retire (.signBit wrapper) run.finish ctx₄ env
    (tick + a.length + b.length + d.length + e.length) rel₄ (sign_valid wrapper) (sign_certificate wrapper)
    (board.of_system (sys₁.trans (sys₂.trans (sys₃.trans sys₄)))) view₄
  have throughPair := n₁.append n₂
  have throughMul := throughPair.append (by simpa only [List.length_append, Nat.add_assoc] using n₃)
  have throughCanonical := throughMul.append (by simpa only [List.length_append, Nat.add_assoc] using n₄)
  have complete := throughCanonical.append (by simpa only [List.length_append, Nat.add_assoc] using n₅)
  exact ⟨m₅, s₅, complete, view₅, sys₁.trans (sys₂.trans (sys₃.trans (sys₄.trans sys₅))), rel₅⟩

end Crypto.BlsG1Compress.RISCV64
