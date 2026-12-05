import Proofs.BlsFp12Square.ARMMultiplyInvocation
import Proofs.BlsFp12Square.ARMViewReplay
import Proofs.BlsFp12Square.ARMChildResult
import Proofs.BlsFp12Mul.Values
import Proofs.BlsFp6Mul.ARMSerial

namespace Crypto.BlsFp12Square.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_pc view_sp view_reg view_scoped code_view
  restrict_byte_read restrict_byte_write readWords_view readFp6_view)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsFp6Neg (readFp6 fullRegion)
open Crypto.BlsFp6Mul (toFp6 fromFp6)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.HMACSHA256.ARM64 (savedRegister)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8500000 in
theorem multiply_execution {base : Word} (c : Invocation base) {s : Arm64.State}
    (i : Fin 3) (a b : Operand) (here : Located base c.cpu s ⟨.scratch i, .multiply a b⟩)
    (loaded : Loaded base s) (ctx : Context base c.cpu s)
    (ca : (readFp6 s.mem (a.address (layout c.cpu))).canonical)
    (cb : (readFp6 s.mem (b.address (layout c.cpu))).canonical) :
    ∃ out events, LinkedExecution base s events out ∧ ChildResult c.cpu s out ⟨.scratch i, .multiply a b⟩ ∧
      ∃ (p : Word) (child : BlsFp6Mul.ARM64.Invocation p) (nativeOut : Arm64.State),
        child.cpu = view (BlsFp6Mul.ARM64.parameters p s) s ∧
        BlsFp6Mul.ARM64.Transcript p child.cpu nativeOut events := by
  let entry := base + BitVec.ofInt 64 arm64MulDelta
  let sc := BlsFp6Mul.ARM64.parameters entry s
  let child := multiply_invocation c i a b here loaded ctx ca cb
  have aligned : entry.toNat % 4 = 0 := (codeLoaded_iff.mp (child.placed .wrapper)).1
  obtain ⟨nativeOut, events, trace, native, observed⟩ := BlsFp6Mul.ARM64.serial child aligned
  obtain ⟨out, exactTrace, same, frame⟩ := restore_path (scope := sc) (lift_multiply rfl trace) s rfl
  have reg (r : Arm64.Reg) : nativeOut.readReg64 r = out.readReg64 r :=
    (congrArg (fun t : Arm64.State => t.readReg64 r) same).trans (view_reg _ _ _)
  have dest : (BlsFp6Mul.ARM64.layout child.cpu).result = workAt (layout c.cpu) i := here.output
  have lhs : (BlsFp6Mul.ARM64.layout child.cpu).left = a.address (layout c.cpu) := here.first
  have rhs : (BlsFp6Mul.ARM64.layout child.cpu).right = b.address (layout c.cpu) := here.second b rfl
  have result : ChildResult c.cpu s out ⟨.scratch i, .multiply a b⟩ := by
    refine ⟨⟨?_, ?_⟩, (congrArg Arm64.State.pc same).symm.trans native.returns,
      (congrArg Arm64.State.sp same).symm.trans native.stack,
      (congrArg Arm64.State.status same).symm.trans native.live,
      (reg _).symm.trans (native.saved 2), (reg _).symm.trans (native.saved 3),
      (reg _).symm.trans (native.saved 4), (reg _).symm.trans native.platform.1,
      (congrArg Arm64.State.vregs same).symm.trans native.platform.2.1,
      (congrArg Arm64.State.fpsr same).symm.trans native.platform.2.2.1,
      (congrArg Arm64.State.tpidrEl0 same).symm.trans native.platform.2.2.2⟩
    · have value := native.value
      rw [dest, lhs, rhs, congrArg Arm64.State.mem same, view_mem, readFp6_view] at value
      change (readFp6 out.mem (workAt (layout c.cpu) i)).values = _
        at value
      change _ = fromFp6 (read (layout c.cpu) s.mem a * read (layout c.cpu) s.mem b)
      change (readFp6 out.mem (workAt (layout c.cpu) i)).values =
        BlsFp6Mul.ethlibReference (readFp6 (restrictMem sc s.mem) (a.address (layout c.cpu))).bytes
          (readFp6 (restrictMem sc s.mem) (b.address (layout c.cpu))).bytes at value
      rw [readFp6_view, readFp6_view] at value
      exact value
    · intro p away childOut
      apply frame p
      intro touched
      rcases touched with write | frameHit
      · apply childOut
        change (fullRegion (workAt (layout c.cpu) i)).Contains p
        exact dest ▸ write
      · exact away ((show BlsFp6Mul.ARM64.stack child.cpu = (layout c.cpu).child from by
          change BlsFp6Mul.ARM64.stack s = _
          unfold BlsFp6Mul.ARM64.stack
          rw [here.stack]
          apply congrArg (fun q => Region.mk q 1248)
          change c.cpu.sp - 960#64 - 1248#64 = c.cpu.sp - 2208#64 + 0#64
          bv_omega) ▸ frameHit)
  exact ⟨out, events, exactTrace, result, entry, child, nativeOut, rfl, observed⟩

end Crypto.BlsFp12Square.ARM64
