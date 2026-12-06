import Proofs.KzgChallenge.RISCVView
import Proofs.KzgFrFromDigest.RISCVEqual

set_option autoImplicit false

namespace Crypto.Kzg.Challenge.RISCV64.Digest

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement)
open Crypto.Poly1305.RISCV64 (Replay)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_read8 restricted_read64)
open Crypto.Kzg.FrFromDigest (digestAt referenceBytes)
open Crypto.Kzg.FrFromDigest.RISCV64 (Result Path encode called multiplied finished
  outputRegion savedReg multiplyBase transfer afterCall native_path result_of_schedule)
open Crypto.Kzg.FrMul.RISCV64 (SerialResult)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

abbrev ChildInvocation := Crypto.Kzg.FrFromDigest.RISCV64.Invocation
abbrev childScope := Crypto.Kzg.FrFromDigest.RISCV64.scope

structure Run {base : Addr} (child : ChildInvocation base) (entry : CPU)
    (head body tail : List (List Access)) (mid middle out : CPU) : Prop where
  original : Path child head body tail
  wrapper : Replay Crypto.Kzg.FrFromDigest.riscvInstructions base entry transfer head mid
  multiply : Replay Crypto.Kzg.FrMul.riscvInstructions (multiplyBase base) mid
    Crypto.Kzg.FrMul.RISCV64.program body middle
  returnPath : Replay Crypto.Kzg.FrFromDigest.riscvInstructions base middle afterCall tail out
  projected : finished child.cpu = view (childScope base entry) out
  result : Result child (finished child.cpu)
  frame : ∀ p, ¬(childScope base entry).exclusive p → out.mem.cells p = entry.mem.cells p

set_option maxHeartbeats 3000000 in
theorem execute {base : Addr} {entry : CPU} (child : ChildInvocation base)
    (project : child.cpu = view (childScope base entry) entry) :
    ∃ head body tail mid middle out, Run child entry head body tail mid middle out := by
  obtain ⟨words, mul⟩ := child.native_mul
  obtain ⟨head, body, tail, original⟩ := native_path child words mul
  obtain ⟨mid, h, projectedMid, frameMid⟩ := restore_replay original.wrapper entry project
  obtain ⟨middle, b, projectedBody, frameBody⟩ := restore_replay original.inner mid projectedMid
  obtain ⟨out, t, projected, frameTail⟩ := restore_replay original.tail middle projectedBody
  have result := result_of_schedule child original mul (BorrowAgreement.refl _ _)
  exact ⟨head, body, tail, mid, middle, out, original, h, b, t, projected, result, fun p away =>
    (frameTail p away).trans ((frameBody p away).trans (frameMid p away))⟩

theorem real_bytes {base : Addr} {entry mid middle out : CPU} {child : ChildInvocation base}
    {head body tail : List (List Access)} (ran : Run child entry head body tail mid middle out)
    (original : child.cpu = view (childScope base entry) entry) :
    encode (readLimbs out.mem (outputRegion entry).base) = referenceBytes (digestAt entry.mem (entry.reg 11#5)) := by
  have value := ran.result.bytes
  rw [ran.projected, original] at value
  simpa only [Crypto.P256.ModAdd.RISCV64.readLimbs, Crypto.BlsFp6Mul.RISCV64.view_mem,
    Crypto.BlsFp6Mul.RISCV64.view_register, outputRegion, digestAt, _root_.AES128GHASH.RV64.octets,
    restricted_read8, restricted_read64] using value

theorem real_control {base : Addr} {entry mid middle out : CPU} {child : ChildInvocation base}
    {head body tail : List (List Access)} (ran : Run child entry head body tail mid middle out)
    (original : child.cpu = view (childScope base entry) entry) :
    out.pc = entry.reg 1#5 ∧ out.reg 2#5 = entry.reg 2#5 ∧
      (∀ i : Fin 13, out.reg (savedReg i) = entry.reg (savedReg i)) ∧
      ∀ r ∈ ([3#5, 4#5] : List Crypto.RISCV64.Reg), out.reg r = entry.reg r := by
  have pc := ran.result.pc
  have sp := ran.result.sp
  have saved := ran.result.calleeSaved
  have fixed := ran.result.fixed
  rw [ran.projected, original] at pc sp saved fixed
  exact ⟨pc, sp, saved, fixed⟩

end Crypto.Kzg.Challenge.RISCV64.Digest
