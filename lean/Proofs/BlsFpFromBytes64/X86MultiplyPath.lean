import Proofs.BlsFpFromBytes64.X86MulStage
import Proofs.BlsFpFromBytes64.X86SharedMemory

namespace Crypto.BlsFpFromBytes64.X86_64

variable {profile : Profile}

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.X86_64.StandardCall (readLimbs resultRegion)
open Crypto.ChaCha20.X86_64 (execute)

structure MultiplyPath {base : Val} (c : Invocation profile base) (i : Stage) (s u v : Cpu)
    (words : Words) : Prop where
  call : Entered i base s u
  native : MontgomeryResult u v words
  input : MontgomeryInputs profile u (Image.mul.address base)
  pc : v.rip = base + BitVec.ofNat 64 (i.callOffset + 5)
  pointers : Pointers c.cpu v
  value : words.value = Crypto.BlsFpMul.referenceValue
    (readLimbs u.mem (childLeft c.cpu i).base).value
    (readLimbs u.mem (childRight base c.cpu i).base).value

attribute [local irreducible] entered execute readLimbs byteView

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5500000 in
theorem multiply_path {base : Val} (c : Invocation profile base) (i : Stage) (mul : i.callee = .mul)
    {s : Cpu} {past : List Event} (prior : LinkedReplay (family profile base) c.authority c.cpu past s)
    (ptr : Pointers c.cpu s) (pc : s.rip = base + BitVec.ofNat 64 i.setupOffset) (live : s.ms = none) :
    let u := entered i s
    let v := execute profile.mulCode u
    ∃ events head tail words, LinkedReplay (family profile base) c.authority s events v ∧
      events = head ++ tail ∧ DispatchTrace i s head ∧ tail = profile.observeMul profile.mulCode u ∧
      MultiplyPath c i s u v words := by
  let u := entered i s
  let v := execute profile.mulCode u
  have root := c.codeAuthority .wrapper
  have wrapper := prior.keeps_code ⟨root.code, root.separate⟩ (c.loaded .wrapper)
  obtain ⟨head, pre, call, seen⟩ := route_call c i ptr pc live wrapper
  have through := prior.append pre
  have child := c.codeAuthority .mul
  have loaded := through.keeps_code ⟨child.code, child.separate⟩ (c.loaded .mul)
  have modulusReady : readLimbs u.mem (tableRegion base .mulModulus profile).base = Crypto.BlsFpNeg.modulusWords := by
    rw [native_readLimbs, table_words c through, c.mulModulus]
  have inverse := (table_word c through .mulModulus 48 (by change 56 ≤ 56; decide)).trans c.mulInverse
  have right : (readLimbs u.mem (childRight base c.cpu i).base).value < modulus := by
    cases i
    · change (readLimbs u.mem (tableRegion base .radixSquared profile).base).value < modulus
      rw [native_readLimbs, table_words c through .radixSquared]
      have h : (readWords (byteView c.cpu.mem) (tableRegion base .radixSquared profile).base).value = radixSquared :=
        c.squaredValue
      rw [h]
      exact radix_squared_canonical
    · change (readLimbs u.mem (tableRegion base .radixCubed profile).base).value < modulus
      rw [native_readLimbs, table_words c through .radixCubed]
      have h : (readWords (byteView c.cpu.mem) (tableRegion base .radixCubed profile).base).value = radixCubed :=
        c.cubedValue
      rw [h]
      exact radix_cubed_canonical
    · cases mul
  have input := child_mul_inputs c ptr call mul modulusReady inverse right
  have frame := child_stack_exact ptr call
  have dest : resultRegion u = childOutput c.cpu i := by
    unfold resultRegion
    rw [(child_pointers ptr call).1]
    cases i <;> rfl
  obtain ⟨tail, words, run, native, traced⟩ := execute_montgomery loaded child input
    (child_multiply_grants c ptr call)
    (by rw [frame]; exact child_frame_valid c)
    (by rw [dest]; exact child_output_valid c i)
    (by rw [frame, dest]; exact child_frame_output c i) (return_canonical c call)
  have ret := native.returns.trans (return_word c call)
  have st : v.regs.get .rsp = c.cpu.regs.get .rsp - 200#64 := by
    rw [native.stack, call.rsp, BitVec.sub_add_cancel, ptr.stack]
  have out : v.regs.get .rbx = c.cpu.regs.get .rsi := native.rbx.trans (call.saved.trans ptr.destination)
  exact ⟨_, head, tail, words, pre.append run, rfl, seen, traced,
    ⟨call, native, input, ret, ⟨st, out⟩, child_multiply_value c ptr call native⟩⟩

end Crypto.BlsFpFromBytes64.X86_64
