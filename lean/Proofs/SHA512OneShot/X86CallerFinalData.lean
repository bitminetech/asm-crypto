import Proofs.SHA512OneShot.X86CallerFinalSite
import Proofs.SHA512OneShot.X86FinalizeBody

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Digest (messageBlocks firstPadBlock)
open Crypto.SHA512Block.X86_64 (updateSaved wrapperUpdateEntry)
open Crypto.ARM64.Imported (caller_region_contains_offset address_delta)
open Crypto.HMACSHA256.X86_64 (store64_outside savedBase frame_saved_memory frame_saved_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.X86_64 (byteView byteView_read64 read64_write64)

private theorem framePos (s : Cpu) (off : Nat) :
    s.regs.get .rsp - 264#64 + BitVec.ofNat 64 off =
      s.regs.get .rsp - 1032#64 + BitVec.ofNat 64 (768 + off) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  have same : s.regs.get .rsp - 264#64 = s.regs.get .rsp - 1032#64 + 768#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [same]

theorem launchStack {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) :
    (callerFinalizeEntry s m).regs.get .rsp = s.regs.get .rsp - 272#64 := by
  have place := callerUpdateReturn call
  let mid := callerFinalSite s m
  have args : mid.regs.get .rsp = s.regs.get .rsp - 264#64 ∧ mid.ms = none ∧ mid.rip = base + 48#64 := by
    change (run Crypto.SHA512Block.X86_64.finalArgs (callerUpdated s m)).regs.get .rsp = _ ∧
      (run Crypto.SHA512Block.X86_64.finalArgs (callerUpdated s m)).ms = _ ∧
      (run Crypto.SHA512Block.X86_64.finalArgs (callerUpdated s m)).rip = _
    simp (config := {decide := true}) [Crypto.SHA512Block.X86_64.finalArgs, step, Cpu.stopped, place.live,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Value.trunc_q,
      Regs.get_set_ne, place.stack, place.pc, BitVec.add_assoc]
  have target : canonical (mid.rip + 5#64 + 347#64) = true := by
    rw [args.2.2, BitVec.add_assoc, BitVec.add_assoc]
    exact call.canonical _ (.inl (.inl (.inr (caller_region_contains_offset _ call.memory.imageValid 400
      (by change 400 < 2512; decide)))))
  have push := (Crypto.Ed25519.PublicKey.X86_64.call_operands mid 347#64 args.2.1 target).2.2.2.2.1
  rw [show (callerFinalizeEntry s m).regs.get .rsp = _ from push, args.1, BitVec.sub_sub]
  rfl

set_option maxRecDepth 8192 in
theorem finalSave_keeps {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (p : Val)
    (link : 8 ≤ (p - (s.regs.get .rsp - 272#64)).toNat)
    (slots : 48 ≤ (p - (s.regs.get .rsp - 320#64)).toNat) :
    (callerFinalizeSaved s m).mem.read p = (callerUpdateBody s m).mem.read p := by
  let entry := callerFinalizeEntry s m
  have site := callerFinalizeSite call
  have saves : savedBase entry = s.regs.get .rsp - 320#64 := by
    rw [savedBase, show entry.regs.get .rsp = _ from launchStack call, BitVec.sub_sub]
    rfl
  rw [site.memory, ← frame_saved_memory .entry]
  exact (frame_saved_outside .entry entry p (by rwa [saves])).trans
    (by rw [show entry.mem = _ from site.launch]; exact store64_outside _ _ _ _ link)

theorem finalSave_contextByte {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (off : Nat) (fits : off < 200) :
    (callerFinalizeSaved s m).mem.read (s.regs.get .rsp - 264#64 + BitVec.ofNat 64 off) =
      (callerUpdateBody s m).mem.read (s.regs.get .rsp - 264#64 + BitVec.ofNat 64 off) := by
  apply finalSave_keeps call
  · have num : s.regs.get .rsp - 264#64 + BitVec.ofNat 64 off =
        s.regs.get .rsp - 272#64 + BitVec.ofNat 64 (8 + off) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      have same : s.regs.get .rsp - 264#64 = s.regs.get .rsp - 272#64 + 8#64 := by
        simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
      rw [same]
    rw [num, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 + off < 2^64)]
    omega
  · have num : s.regs.get .rsp - 264#64 + BitVec.ofNat 64 off =
        s.regs.get .rsp - 320#64 + BitVec.ofNat 64 (56 + off) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      have same : s.regs.get .rsp - 264#64 = s.regs.get .rsp - 320#64 + 56#64 := by
        simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
      rw [same]
    rw [num, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 56 + off < 2^64)]
    omega

set_option maxRecDepth 8192 in
theorem callerPadInput {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) : PadInput (callerFinalizeSaved s m) (BitVec.ofNat 64 m.bytes.size) := by
  let f := callerBlockFront s
  let out := callerFinalizeSaved s m
  let ctx := s.regs.get .rsp - 264#64
  let n := (f.regs.get .r12).toNat % 128
  let count := BitVec.ofNat 64 m.bytes.size
  have front := callerUpdateFront call
  have view := callerFinalizeSite call
  have updated := updateBody_result f (messageBlocks m.bytes.data) (callerUpdateData call)
  have canonicalImage (offset : Nat) (bound : offset < 2512) : canonical (base + BitVec.ofNat 64 offset) = true :=
    call.canonical _ (.inl (.inl (.inr (caller_region_contains_offset _ call.memory.imageValid _ bound))))
  refine ⟨?_, view.live, ?_, ?_⟩
  · change out.mem.readSize .q (out.regs.get .rdi + 64#64) = count
    rw [show out.regs.get .rdi = ctx from view.context, byteView_read64, ← read64_write64 (updateSaved (wrapperUpdateEntry s)).mem
      (ctx + 64#64) count, byteView_read64]
    apply read64_eq_of_cells
    intro j
    let p := ctx + 64#64 + BitVec.ofNat 64 j.val
    have frontIs : f.mem = (updateSaved (wrapperUpdateEntry s)).mem.writeSize .q (ctx + 64#64) count := front.memory
    have savedByte := finalSave_contextByte call (64 + j.val) (by have := j.isLt; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at savedByte
    have known : 128 ≤ (p - (ctx + 72#64)).toNat := by
      unfold p
      rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm ctx, BitVec.add_sub_cancel]
      exact (show ∀ j : Fin 8, 128 ≤ (64#64 + BitVec.ofNat 64 j.val - 72#64).toNat by decide +kernel) j
    have hash : 64 ≤ (p - ctx).toNat := by
      unfold p
      rw [BitVec.add_assoc, address_delta]
      exact (show ∀ j : Fin 8, 64 ≤ (64#64 + BitVec.ofNat 64 j.val).toNat by decide +kernel) j
    have work : 704 ≤ (p - (f.regs.get .rsp - 704#64)).toNat := by
      rw [show f.regs.get .rsp = _ from front.stack, BitVec.sub_sub, show 328#64 + 704#64 = 1032#64 from rfl]
      have position : p = s.regs.get .rsp - 1032#64 + BitVec.ofNat 64 (832 + j.val) := by
        unfold p ctx
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        congr 1
        simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rfl
      rw [position, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
      omega
    have held : (callerUpdateBody s m).mem.read p = f.mem.read p := updated.outside p (fun _ => work)
      (by rw [show f.regs.get .rbx = ctx from front.context]; exact hash)
      (by rw [show f.regs.get .rbx = ctx from front.context]; exact
        (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0 < 128))).trans known)
    rw [frontIs] at held
    exact congrArg (fun b => some (none, b)) (savedByte.trans held)
  · rw [show out.rip = _ from view.pc, BitVec.add_assoc]
    exact canonicalImage 440 (by decide)
  · rw [show out.rip = _ from view.pc, BitVec.add_assoc]
    exact canonicalImage 459 (by decide)

end Crypto.SHA512OneShot.X86_64
