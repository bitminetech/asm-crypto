import Proofs.BlsKeyValidate.X86Exit

set_option maxRecDepth 24000
set_option maxHeartbeats 11000000

namespace Crypto.BlsKeyValidate.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Uncompress.X86_64 (callerEncoded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (observations)

abbrev SamePublic := BlsKeyValidatePoint.X86_64.SamePublic

def instructionBound (adx : Bool) : Nat := BlsKeyValidatePoint.X86_64.instructionBound adx + 23

theorem child_return {base : Val} {s t u : Cpu} (entered : Entered base s t)
    (value : BlsKeyValidatePoint.X86_64.Result t u) :
    u.rip = pointLink base ∧ u.regs.get .rsp = s.regs.get .rsp - 200#64 ∧
    u.regs.get .rbp = s.regs.get .rsi := by
  refine ⟨?_, ?_, ?_⟩
  · rw [value.abi.returnPC, entered.memory, entered.stack, Crypto.X86_64.read64_write64]
  · rw [value.abi.stack, entered.stack]
    bv_omega
  · have keep := value.abi.saved 1
    change u.regs.get .rbp = t.regs.get .rbp at keep
    exact keep.trans entered.savedOutput

theorem widen_child {adx base s t u actual es}
    (walk : LinkedReplay (BlsKeyValidatePoint.X86_64.family adx (pointBase base))
      (childAuthority adx base s t actual) t es u) :
    LinkedReplay (family adx base) (authority adx base s actual) t es u :=
  (BlsKeyValidatePoint.X86_64.weaken walk (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1)).sumRight _

theorem paired_serial {adx base a b actualA actualB} (left : Resources adx base a actualA)
    (right : Resources adx base b actualB) (same : SamePublic a b) :
    ∃ es x y, LinkedReplay (family adx base) (authority adx base a actualA) a es x ∧
      LinkedReplay (family adx base) (authority adx base b actualB) b es y ∧
      es.length ≤ instructionBound adx ∧ Result a x ∧ Result b y := by
  obtain ⟨startA, frontA, enteredA⟩ := launch left.wrapper
  obtain ⟨startB, frontB, enteredB⟩ := launch right.wrapper
  have childA := admit left enteredA frontA
  have childB := admit right enteredB frontB
  have bytesA := child_bytes left enteredA frontA
  have bytesB := child_bytes right enteredB frontB
  have childSame : SamePublic startA startB := by
    refine ⟨?_, ?_, ?_, ?_, bytesA.trans (same.bytes.trans bytesB.symm)⟩
    · rw [enteredA.stack, enteredB.stack, same.stack]
    · rw [enteredA.input, enteredB.input, same.input]
    · rw [enteredA.scratch, enteredB.scratch, same.stack]
    · rw [enteredA.memory, enteredA.stack, enteredB.memory, enteredB.stack,
        Crypto.X86_64.read64_write64, Crypto.X86_64.read64_write64]
  obtain ⟨middle, endA, endB, walkA, walkB, bound, valueA, valueB⟩ :=
    BlsKeyValidatePoint.X86_64.paired_serial childA childB childSame
  obtain ⟨pcA, spA, dstA⟩ := child_return enteredA valueA
  obtain ⟨pcB, spB, dstB⟩ := child_return enteredB valueB
  have preA := frontA.append (widen_child walkA)
  have preB := frontB.append (widen_child walkB)
  obtain ⟨finishA, resultA⟩ := close left preA pcA spA dstA valueA.abi.live
    (bytesA ▸ valueA.status) (close_held left enteredA walkA)
  obtain ⟨finishB, resultB⟩ := close right preB pcB spB dstB valueB.abi.live
    (bytesB ▸ valueB.status) (close_held right enteredB walkB)
  have finalTrace : observations finish endA = observations finish endB := by
    rw [finish_trace endA valueA.abi.live, finish_trace endB valueB.abi.live,
      pcA, pcB, spA, spB, dstA, dstB, same.stack, same.output]
  have launchSame : launchTrace base (a.regs.get .rsp) = launchTrace base (b.regs.get .rsp) := by rw [same.stack]
  refine ⟨(launchTrace base (a.regs.get .rsp) ++ middle) ++ observations finish endA,
    execute finish endA, execute finish endB, preA.append finishA, ?_, ?_, resultA, resultB⟩
  · rw [launchSame, finalTrace]
    exact preB.append finishB
  · simp only [List.length_append]
    have before : (launchTrace base (a.regs.get .rsp)).length = 10 := rfl
    have after : (observations finish endA).length = 13 := by
      rw [finish_trace endA valueA.abi.live]
      rfl
    rw [before, after, instructionBound]
    omega

end Crypto.BlsKeyValidate.X86_64
