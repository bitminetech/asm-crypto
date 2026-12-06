import Proofs.AES128GCMAD.X86HashRun
import Proofs.AES128GCMAD.X86Expansion

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.AES128GCMAE.X86_64 (wrapperPC wrapperStack workspace_address callStack ReadRegion)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint stackRegion)
open Crypto.X86_64 (Event read64_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open AES128GHASH.X86_64 (yRegion frameRegion inputRegion count)

inductive HashSite | aad | ciphertext | lengths

def HashSite.call : HashSite → CallSite
  | .aad => .associated
  | .ciphertext => .authentication
  | .lengths => .lengths

theorem HashSite.target (site : HashSite) (base : Val) : wrapperPC base site.call.target = hashBase base := by
  cases site <;> rfl

def HashSite.returnOffset (site : HashSite) : Nat := site.call.offset + 5

theorem hash_canonical {base : Val} (c : Invocation base) : canonical (hashBase base) = true := by
  have valid := (c.imagesAllowed .hash).code 0 (by decide +kernel)
  simpa only [Image.address, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using valid.1

structure HashArguments {base : Val} (call : Invocation base) (s : Cpu) : Prop where
  live : s.ms = none
  stack : s.regs.get .rsp = wrapperStack call.cpu
  accum : s.regs.get .rdi = wrapperStack call.cpu + 768#64
  key : s.regs.get .rsi = wrapperStack call.cpu + 704#64
  sharedInput : ReadRegion call.authority (inputRegion s)
  inputFrame : (regionSlice (callStack call.cpu) 584 72).Disjoint (inputRegion s)
  inputAccum : (regionSlice (callStack call.cpu) 1432 16).Disjoint (inputRegion s)
  work : WorkRegisters call s

set_option maxRecDepth 11000 in
theorem hash_call_entry {base : Val} (site : HashSite) (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s)
    (pc : s.rip = wrapperPC base site.call.offset) (args : HashArguments call s) :
    let child := step site.call.instruction s
    LinkedReplay (family base) call.authority s [site.call.event s] child ∧ HashWindow call child ∧
      child.mem.readSize .q (child.regs.get .rsp) = wrapperPC base site.returnOffset ∧
      WorkRegisters call child ∧ inputRegion child = inputRegion s ∧
      child.mem = s.mem.writeSize .q (wrapperStack call.cpu - 8#64) (wrapperPC base site.returnOffset) := by
  let child := step site.call.instruction s
  have target : canonical (wrapperPC base site.call.target) = true := by rw [site.target]; exact hash_canonical call
  have callPath := site.call.native pc ((call.images.kept call.imagesAllowed start) .wrapper)
    (call.imagesAllowed .wrapper) args.live target (call_slot_write call args.stack)
  have effect := site.call.entered pc args.live target
  have get (r : GPR) (other : r ≠ .rsp) : child.regs.get r = s.regs.get r := by
    rw [show child = _ from effect, Regs.get_set_ne _ _ _ _ other.symm]
  have stack : child.regs.get .rsp = wrapperStack call.cpu - 8#64 := by
    rw [show child = _ from effect, Regs.get_set_same, args.stack]
  have seen : inputRegion child = inputRegion s := by
    simp only [inputRegion, count, get .rdx (by decide), get .rcx (by decide)]
  have y : yRegion child = regionSlice (callStack call.cpu) 1432 16 := by
    rw [yRegion, get .rdi (by decide), args.accum, workspace_address, BitVec.add_assoc]
    rfl
  have frame : frameRegion child = regionSlice (callStack call.cpu) 584 72 := by
    rw [frameRegion, stackRegion, stack, workspace_address]
    simp [regionSlice, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have ret : child.mem.readSize .q (child.regs.get .rsp) = wrapperPC base site.returnOffset := by
    rw [show child = _ from effect, Regs.get_set_same, read64_write64]
    rfl
  have canonicalRet : canonical (child.mem.readSize .q (child.regs.get .rsp)) = true := by
    rw [ret]
    exact (call.imagesAllowed .wrapper).code site.returnOffset (by cases site <;> decide +kernel) |>.1
  have atHash : child.rip = hashBase base := (congrArg Cpu.rip effect).trans (site.target base)
  refine ⟨callPath, ⟨atHash, (congrArg Cpu.ms effect).trans args.live, stack,
    (get .rdi (by decide)).trans args.accum, (get .rsi (by decide)).trans args.key, canonicalRet,
    seen ▸ args.sharedInput, ?_, ?_⟩, ret, ?_, seen, ?_⟩
  · rw [frame, seen]
    exact args.inputFrame
  · rw [y, seen]
    exact args.inputAccum
  · exact args.work.saved (fun i => get _ (by fin_cases i <;> decide))
  · change child.mem = _
    rw [show child = _ from effect, args.stack]
    rfl

theorem hash_return {base : Val} (site : HashSite) (call : Invocation base) {s out : Cpu}
    (actual : HashResult call s out) (resume : s.mem.readSize .q (s.regs.get .rsp) = wrapperPC base site.returnOffset) :
    out.rip = wrapperPC base site.returnOffset := actual.returns.trans resume

end Crypto.AES128GCMAD.X86_64
