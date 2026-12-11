import Proofs.BlsG1InSubgroup.X86FieldEntry
import Proofs.BlsG1Double.X86StandardMontgomery
import Proofs.BlsG1Double.X86ADXMontgomery
import Proofs.BlsFpAdd.X86StandardSerial

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpNeg.ARM64 (writeWords)

set_option maxRecDepth 16000

namespace StandardMul

open Crypto.BlsFpMul.X86_64.StandardCall

structure Ready (base : Val) (a : Authority) (s : Cpu) : Prop where
  mapped : loaded Crypto.BlsFpMul.Standard.x86Instructions (mulBase base) s
  code : CodeAuthority Crypto.BlsFpMul.Standard.x86Instructions (mulBase base) a
  input : Inputs s (mulBase base)
  grants : CallGrants a (mulBase base) s
  stack : (stackRegion s).Valid
  result : (resultRegion s).Valid
  apart : (stackRegion s).Disjoint (resultRegion s)
  link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true

theorem retire_pair {base : Val} {a b : Authority} {s t : Cpu}
    (left : Ready base a s) (right : Ready base b t) (samePointers : PublicPointers s t) :
    let x := execute stagedCode s
    let y := execute stagedCode t
    ∃ events valueS valueT,
      LinkedReplay (linkedFamily false base) a s events x ∧
      LinkedReplay (linkedFamily false base) b t events y ∧
      NativeResult s x valueS ∧ NativeResult t y valueT ∧ events.length = stagedCode.length := by
  have nativeS := native_result s (mulBase base) left.input left.stack left.result left.apart left.link
  have nativeT := native_result t (mulBase base) right.input right.stack right.result right.apart right.link
  obtain ⟨es, runS⟩ := fragment_replay (off := 0) image_checked (by simpa using left.input.entry)
    left.mapped left.code (call_grants left.input left.grants) nativeS.live
  obtain ⟨et, runT⟩ := fragment_replay (off := 0) image_checked (by simpa using right.input.entry)
    right.mapped right.code (call_grants right.input right.grants) nativeT.live
  have same : et = es := runT.observes.trans
    ((public_trace left.input right.input samePointers).symm.trans runS.observes.symm)
  exact ⟨es, _, _, lift_mulStandard runS, same ▸ lift_mulStandard runT, nativeS, nativeT, runS.event_count⟩

#print axioms retire_pair
end StandardMul

namespace ADXMul

open Crypto.BlsFpMul.X86_64.ADX

structure Ready (base : Val) (a : Authority) (s : Cpu) : Prop where
  mapped : loaded Crypto.BlsFpMul.Standard.x86ADXInstructions (mulBase base) s
  code : CodeAuthority Crypto.BlsFpMul.Standard.x86ADXInstructions (mulBase base) a
  input : Inputs s (mulBase base)
  grants : CallGrants a (mulBase base) s
  stack : (stackRegion s).Valid
  result : (resultRegion s).Valid
  apart : (stackRegion s).Disjoint (resultRegion s)
  link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true

theorem retire_pair {base : Val} {a b : Authority} {s t : Cpu}
    (left : Ready base a s) (right : Ready base b t) (samePointers : PublicPointers s t) :
    let x := execute stagedCode s
    let y := execute stagedCode t
    ∃ events valueS valueT,
      LinkedReplay (linkedFamily true base) a s events x ∧
      LinkedReplay (linkedFamily true base) b t events y ∧
      NativeResult s x valueS ∧ NativeResult t y valueT ∧ events.length = stagedCode.length := by
  have nativeS := native_result s (mulBase base) left.input left.stack left.result left.apart left.link
  have nativeT := native_result t (mulBase base) right.input right.stack right.result right.apart right.link
  obtain ⟨es, runS⟩ := fragment_replay (off := 0) image_checked (by simpa using left.input.entry)
    left.mapped left.code (call_grants left.input left.grants) nativeS.live
  obtain ⟨et, runT⟩ := fragment_replay (off := 0) image_checked (by simpa using right.input.entry)
    right.mapped right.code (call_grants right.input right.grants) nativeT.live
  have same : et = es := runT.observes.trans
    ((public_trace left.input right.input samePointers).symm.trans runS.observes.symm)
  exact ⟨es, _, _, lift_mulADX runS, same ▸ lift_mulADX runT, nativeS, nativeT, runS.event_count⟩

#print axioms retire_pair
end ADXMul

namespace Add

open Crypto.BlsFpAdd.X86_64.Standard

structure Ready (base : Val) (a : Authority) (s : Cpu) : Prop where
  pc : s.rip = addBase base
  live : s.ms = none
  mapped : loaded Crypto.BlsFpAdd.StandardImage.x86Instructions (addBase base) s
  code : CodeAuthority Crypto.BlsFpAdd.StandardImage.x86Instructions (addBase base) a
  grants : EntryGrants (addBase base) a s
  boundary : Boundary (execute entryMoves s)

def stored (s : Cpu) :=
  let a := memoryWords s (s.regs.get .rdi)
  let b := memoryWords s (s.regs.get .rsi)
  writeWords (writeWords (byteView s.mem) (s.regs.get .rdx) (Crypto.BlsFpSub.addLimbs a b).1)
    (s.regs.get .rdx) (Crypto.BlsFpAdd.addResidues a b)

theorem retire_pair {adx : Bool} {base : Val} {a b : Authority} {s t : Cpu}
    (left : Ready base a s) (right : Ready base b t) (samePointers : EntryPublic s t) :
    let x := execute fullCode s
    let y := execute fullCode t
    ∃ events, LinkedReplay (linkedFamily adx base) a s events x ∧
      LinkedReplay (linkedFamily adx base) b t events y ∧
      byteView x.mem = stored s ∧ byteView y.mem = stored t ∧
      x.ms = none ∧ y.ms = none ∧
      x.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ y.rip = t.mem.readSize .q (t.regs.get .rsp) ∧
      x.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ y.regs.get .rsp = t.regs.get .rsp + 8#64 ∧
      x.regs.get .rax = 0#64 ∧ y.regs.get .rax = 0#64 ∧ events.length = fullCode.length := by
  obtain ⟨es, runS⟩ := entry_path left.pc left.mapped left.live left.code left.grants
  obtain ⟨et, runT⟩ := entry_path right.pc right.mapped right.live right.code right.grants
  have same := entry_public runT runS right.live left.live
    ⟨samePointers.pc.symm, samePointers.left.symm, samePointers.right.symm, samePointers.result.symm, samePointers.stack.symm⟩ right.pc
  obtain ⟨memS, liveS, pcS, spS, statusS⟩ := entry_serial s left.live left.boundary
  obtain ⟨memT, liveT, pcT, spT, statusT⟩ := entry_serial t right.live right.boundary
  exact ⟨es, lift_add runS, same ▸ lift_add runT, memS, memT, liveS, liveT, pcS, pcT, spS, spT,
    statusS, statusT, runS.event_count⟩

#print axioms retire_pair
end Add

end Crypto.BlsG1InSubgroup.X86_64
