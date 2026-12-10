import Proofs.BlsG1Uncompress.X86CallerFinishAccess

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Uncompress.ARM64 (imageLiteralWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase savedOffset)
open EthLib.Base.ByteOrder (toLE)

structure CallerFiniteFacts (s out : Cpu) (x y : Nat) : Prop where
  abi : CallerABI s out
  status : out.regs.get .rax = 0#64
  xBytes : (readWords (byteView out.mem) (s.regs.get .rsi)).bytes = toLE 48 x
  yBytes : (readWords (byteView out.mem) (s.regs.get .rsi + 48#64)).bytes = toLE 48 y
  zBytes : (readWords (byteView out.mem) (s.regs.get .rsi + 96#64)).bytes = (imageLiteralWords .one).bytes

theorem caller_finite_finish_paired {fast : Bool} {base : Val} {rightsA rightsB : Authority}
    {a b s t : Cpu} {n : Nat} {events}
    (left : CallerResources fast base rightsA a) (right : CallerResources fast base rightsB b)
    (stackEq : a.regs.get .rsp = b.regs.get .rsp) (outputEq : a.regs.get .rsi = b.regs.get .rsi)
    (pa : LinkedReplay (completeFamily fast base) (callerAuthority fast base a rightsA) a events s)
    (pb : LinkedReplay (completeFamily fast base) (callerAuthority fast base b rightsB) b events t)
    (fa : CallerSelectedRoot base true a s n) (fb : CallerSelectedRoot base true b t n) :
    ∃ es, LinkedReplay (completeFamily fast base) (callerAuthority fast base a rightsA) a es (finiteReturned s) ∧
      LinkedReplay (completeFamily fast base) (callerAuthority fast base b rightsB) b es (finiteReturned t) ∧
      CallerFiniteFacts a (finiteReturned s) (callerX a) n ∧
      CallerFiniteFacts b (finiteReturned t) (callerX b) n ∧ es.length ≤ events.length + 100 := by
  obtain ⟨imageA, codeA⟩ := caller_wrapper_code left
  obtain ⟨imageB, codeB⟩ := caller_wrapper_code right
  have aa := caller_finish_access left pa fa.pc fa.live fa.stack fa.checkpoint.output
  have ab := caller_finish_access right pb fb.pc fb.live fb.stack fb.checkpoint.output
  obtain ⟨_, ra, rb, _, ca, cb, count⟩ := finite_finish_paired fast s t fa.pc fb.pc
    (pa.keeps_code ⟨codeA.code, codeA.separate⟩ imageA)
    (pb.keeps_code ⟨codeB.code, codeB.separate⟩ imageB)
    codeA codeB fa.live fb.live (by rw [fa.stack, fb.stack, stackEq])
    (by rw [fa.checkpoint.output, fb.checkpoint.output, outputEq]) aa ab
  have result {o u : Cpu} {rights : Authority} {first copy : List Crypto.X86_64.Event}
      (res : CallerResources fast base rights o) (f : CallerSelectedRoot base true o u n)
      (start : LinkedReplay (completeFamily fast base) (callerAuthority fast base o rights) o first u)
      (copied : LinkedReplay (profileWrapperFamily fast base) (callerAuthority fast base o rights) u copy (finiteCopied u))
      (access : FinishAccess base (callerAuthority fast base o rights) u) :
      CallerFiniteFacts o (finiteReturned u) (callerX o) n := by
    obtain ⟨sp, out, live, _⟩ := one_replay_frame .finiteZ base u f.live f.pc
    change (finiteOne u).regs.get .rsp = _ at sp
    change (finiteOne u).regs.get .rbp = _ at out
    change (finiteOne u).ms = none at live
    have cp := copy_output (finiteOne u) live (by rw [sp]; exact access.stack)
      (by rw [out]; exact access.output) (by rw [sp, out]; exact access.apart)
    have frameStack : (finiteCopied u).regs.get .rsp = o.regs.get .rsp - 264#64 :=
      cp.stack.trans (sp.trans f.stack)
    have saved (i : Fin 6) : (finiteCopied u).mem.readSize .q (savedBase o + BitVec.ofNat 64 (savedOffset i)) =
        (pushedMemory o 6).readSize .q (savedBase o + BitVec.ofNat 64 (savedOffset i)) := by
      rw [← before_output_saved_word res f.checkpoint i]
      apply Mem.readN_congr
      intro j fits
      have held := caller_saved_byte res i j fits
      apply finite_copy_kept access.literal access.z access.notLiteral access.stack access.output access.apart f.pc f.live
      · rw [show copiedRegion (u.regs.get .rsp + 96#64) 6 = _ from caller_stack_window f.stack 96 48]
        exact fun h => regionSlices_disjoint _ 1200 48 1320 48
          (caller_frame_valid res) (by decide) (by change _ ≤ 1368; decide) _ ⟨h, held⟩
      · rw [show copyRegion (u.regs.get .rbp) 18 = callerOutput o by rw [f.checkpoint.output]; rfl]
        exact fun h => res.stackOutput _ ⟨regionSlice_inside _ 1320 48 (caller_frame_valid res)
          (by change _ ≤ 1368; decide) _ held, h⟩
    obtain ⟨abi, status⟩ := caller_return_abi res (start.append (wrapper_in_complete copied))
      frameStack cp.live saved true
    obtain ⟨_, _, _, xs, ys, zs⟩ := finite_finish_result u f.pc f.live access
    have one := caller_literal_words res start .one (by change 48 ≤ 48; decide)
    have bytes (w : Crypto.BlsFpNeg.Words) (k : Nat) (eq : w.value = k) : w.bytes = toLE 48 k := by
      rw [← eq, ← Crypto.BlsFpNeg.ofLE_words, EthLib.Base.ByteOrder.toLE_ofLE]
    have inputX : readWords (byteView u.mem) (u.regs.get .rsp) = readLimbs u.mem (u.regs.get .rsp) :=
      (native_limbs _ _).symm
    have inputY : readWords (byteView u.mem) (u.regs.get .rsp + 48#64) =
        readLimbs u.mem (u.regs.get .rsp + 48#64) := (native_limbs _ _).symm
    have rbp := f.checkpoint.output
    rw [rbp, inputX, bytes _ _ f.x] at xs
    rw [rbp, inputY, bytes _ _ f.y] at ys
    change readWords (byteView u.mem) (base + BitVec.ofNat 64 x86OneDelta) = _ at one
    rw [rbp, one] at zs
    exact ⟨abi, status, xs, ys, zs⟩
  exact ⟨_, pa.append (wrapper_in_complete ra), pb.append (wrapper_in_complete rb),
    result left fa pa ca aa, result right fb pb cb ab, by simp only [List.length_append]; omega⟩

end Crypto.BlsG1Uncompress.X86_64

