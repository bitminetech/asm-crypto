import Proofs.SHA512OneShot.X86CallerUpdateData

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Digest (messageBlocks)
open Crypto.Baseline (Authority)
open Crypto.SHA512Block.X86_64 (wrapperUpdateEntry wrapperInitialized wrapperUpdateSite updateArgs updateSaved seedCall)
open Crypto.Ed25519.PublicKey.X86_64 (seedWrapper_initializedView updateReady_effect call_operands)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset frame_saved_memory frame_saved_word frame_saved_outside store64_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (savedReg read64_write64 byteView byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Poly1305.X86_64 (enteredCaller entered_caller_state caller_enter_execution)

def callerUpdateBody (s : Cpu) (m : ByteList) :=
  updateBody (callerBlockFront s) (messageBlocks m.bytes.data)

def callerUpdated (s : Cpu) (m : ByteList) := callReturn 8#64 4 (callerUpdateBody s m)

private theorem linkWord {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) :
    (wrapperUpdateEntry s).mem.readSize .q (s.regs.get .rsp - 272#64) = base + 42#64 := by
  let args := wrapperUpdateSite s
  let entry := wrapperUpdateEntry s
  have view := seedWrapper_initializedView (callerInitMemory call) (callerInitData call)
  have passed := updateReady_effect (wrapperInitialized s) view.live
  have pc : args.rip = base + 37#64 := by
    change (run updateArgs (wrapperInitialized s)).rip = _
    rw [passed.1, view.pc, BitVec.add_assoc]
    rfl
  have target : canonical (args.rip + 5#64 + 134#64) = true := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    exact call.canonical _ (.inl (.inl (.inr (caller_region_contains_offset _ call.memory.imageValid 176 (by change 176 < 2512; decide)))))
  have place := callerUpdateEntry call
  have stored := (call_operands args 134#64 passed.2.1 target).2.2.2.2.2
  change entry.mem.readSize .q _ = _
  rw [show entry.mem = _ from stored, ← show entry.regs.get .rsp = _ from place.stack,
    show entry.regs.get .rsp = _ from (call_operands args 134#64 passed.2.1 target).2.2.2.2.1,
    read64_write64, pc, BitVec.add_assoc]
  rfl

private theorem savedUpdateWord {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (i : Fin 6) :
    (updateSaved (wrapperUpdateEntry s)).mem.readSize .q (s.regs.get .rsp - 320#64 + BitVec.ofNat 64 (savedOffset i)) =
      (wrapperUpdateEntry s).regs.get (savedReg i) := by
  let entry := wrapperUpdateEntry s
  have start := callerUpdateEntry call
  have savedAddr : savedBase entry = s.regs.get .rsp - 320#64 := by
    rw [savedBase, show entry.regs.get .rsp = _ from start.stack, BitVec.sub_sub]
    rfl
  rw [← savedAddr, show updateSaved entry = enteredCaller entry 8#64 4 from
    caller_enter_execution entry _ _ start.live, (entered_caller_state entry 8#64 4).2.2.2, ← frame_saved_memory .entry]
  exact frame_saved_word .entry entry i

private theorem addBack (p delta width : Val) :
    p + delta - (p - width) = delta + width := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc
    p + delta + (-p + width) = (p + -p) + (delta + width) := by ac_rfl
    _ = delta + width := by rw [← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.zero_add]

private theorem stableSave {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (p : Val) (pos : Nat) (frame : p = s.regs.get .rsp - 328#64 + BitVec.ofNat 64 pos)
    (above : 8 ≤ pos) (below : pos < 64) :
    (callerUpdateBody s m).mem.read p = (updateSaved (wrapperUpdateEntry s)).mem.read p := by
  let front := callerBlockFront s
  have stage := callerUpdateFront call
  have result := updateBody_result front (messageBlocks m.bytes.data) (callerUpdateData call)
  have arithmetic (off : Nat) (low : pos < off) (small : off ≤ 144) (need : Nat) (atMost : need ≤ 128) :
      need ≤ (p - (s.regs.get .rsp - 328#64 + BitVec.ofNat 64 off)).toNat := by
    rw [frame, ← BitVec.sub_sub, BitVec.add_comm (s.regs.get .rsp - 328#64), BitVec.add_sub_cancel,
      BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : pos < 2^64), Nat.mod_eq_of_lt (by omega : off < 2^64)]
    rw [Nat.mod_eq_of_lt (by omega : 2^64 - off + pos < 2^64)]
    omega
  have work : front.regs.get .rsp - 704#64 = s.regs.get .rsp - 328#64 - 704#64 := by rw [show front.regs.get .rsp = _ from stage.stack]
  have hash : front.regs.get .rbx = s.regs.get .rsp - 328#64 + 64#64 := by
    rw [show front.regs.get .rbx = _ from stage.context]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have buffer : front.regs.get .rbx + 72#64 = s.regs.get .rsp - 328#64 + 136#64 := by
    rw [hash, BitVec.add_assoc]; rfl
  have lower : 704 ≤ (p - (front.regs.get .rsp - 704#64)).toNat := by
    rw [frame, work, addBack, BitVec.toNat_add, show (704#64).toNat = 704 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos < 2^64),
      Nat.mod_eq_of_lt (by omega : pos + 704 < 2^64)]
    omega
  have old : (callerUpdateBody s m).mem.read p = front.mem.read p :=
    result.outside p (fun _ => lower) (by rw [hash]; exact arithmetic 64 below (by decide) 64 (by decide))
      (by rw [buffer]; exact arithmetic 136 (by omega) (by decide) _ (Nat.le_of_lt (Nat.mod_lt _ (by decide))))
  rw [old, show front.mem = _ from stage.memory, store64_outside]
  have loc : s.regs.get .rsp - 264#64 + 64#64 = s.regs.get .rsp - 328#64 + 128#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  rw [loc]
  exact arithmetic 128 (by omega) (by decide) 8 (by decide)

private theorem bodySaved {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (off : Nat) (begin : 8 ≤ off) (ends : off + 8 ≤ 64) :
    (callerUpdateBody s m).mem.readSize .q (s.regs.get .rsp - 328#64 + BitVec.ofNat 64 off) =
      (updateSaved (wrapperUpdateEntry s)).mem.readSize .q (s.regs.get .rsp - 328#64 + BitVec.ofNat 64 off) := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  let p := s.regs.get .rsp - 328#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j.val
  have kept := stableSave call p (off + j.val) (by simp only [p, BitVec.ofNat_add, BitVec.add_assoc])
    (by omega) (by have := j.isLt; omega)
  exact congrArg (fun byte => some (none, byte)) kept

structure CallerUpdateReturn (base : Val) (s out : Cpu) (m : ByteList) : Prop where
  pc : out.rip = base + 42#64
  stack : out.regs.get .rsp = s.regs.get .rsp - 264#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = (wrapperUpdateEntry s).regs.get (savedReg i)
  status : out.regs.get .rax = 0#64
  live : out.ms = none
  memory : out.mem = (callerUpdateBody s m).mem

set_option maxRecDepth 8192 in
theorem callerUpdateBody_link {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) :
    let body := callerUpdateBody s m
    body.mem.readSize .q (body.regs.get .rsp + 8#64 + 48#64) = base + 42#64 := by
  let entry := wrapperUpdateEntry s
  let body := callerUpdateBody s m
  have front := callerUpdateFront call
  have stage := callerUpdateEntry call
  have view := updateBody_control (callerBlockFront s) (messageBlocks m.bytes.data) (callerUpdateData call)
  have sp : body.regs.get .rsp = s.regs.get .rsp - 328#64 := view.stack.trans front.stack
  change body.mem.readSize .q (body.regs.get .rsp + 8#64 + 48#64) = base + 42#64
  rw [sp, BitVec.add_assoc, show 8#64 + 48#64 = BitVec.ofNat 64 56 from rfl, bodySaved call 56 (by decide) (by decide)]
  have linkAddr : s.regs.get .rsp - 328#64 + 56#64 = s.regs.get .rsp - 272#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  rw [linkAddr]
  have after := caller_enter_execution entry 8#64 4 stage.live
  rw [show updateSaved entry = _ from after, (entered_caller_state entry 8#64 4).2.2.2,
    ← frame_saved_memory .entry]
  rw [← linkWord call]
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  apply congrArg (fun byte => some (none, byte))
  apply frame_saved_outside .entry
  rw [savedBase, show entry.regs.get .rsp = _ from stage.stack, addBack]
  exact (show ∀ j : Fin 8, 48 ≤ (BitVec.ofNat 64 j.val + 48#64).toNat by decide +kernel) j

set_option maxRecDepth 8192 in
theorem callerUpdateReturn {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) : CallerUpdateReturn base s (callerUpdated s m) m := by
  let entry := wrapperUpdateEntry s
  let body := callerUpdateBody s m
  have front := callerUpdateFront call
  have stage := callerUpdateEntry call
  have view := updateBody_control (callerBlockFront s) (messageBlocks m.bytes.data) (callerUpdateData call)
  have sp : body.regs.get .rsp = s.regs.get .rsp - 328#64 := view.stack.trans front.stack
  have link := callerUpdateBody_link call
  have canonicalLink : canonical (body.mem.readSize .q (body.regs.get .rsp + 8#64 + 48#64)) = true := by
    rw [link]
    exact call.canonical _ (.inl (.inl (.inr (caller_region_contains_offset _ call.memory.imageValid 42 (by change 42 < 2512; decide)))))
  have abi := callReturn_effect body 8#64 4 view.live canonicalLink
  refine ⟨abi.returns.trans link, ?_, ?_, abi.status, abi.live, abi.memory⟩
  · rw [show (callerUpdated s m).regs.get .rsp = _ from abi.stack, sp, BitVec.add_assoc]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · intro i
    have kept := abi.saved i
    rw [sp, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add,
      bodySaved call _ (by omega) (by change 8 + 8 * (5 - i.val) + 8 ≤ 64; omega)] at kept
    have loc : s.regs.get .rsp - 328#64 + BitVec.ofNat 64 (8 + 8 * (5 - i.val)) =
        s.regs.get .rsp - 320#64 + BitVec.ofNat 64 (savedOffset i) := by
      unfold savedOffset
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      have shift : s.regs.get .rsp - 328#64 + 8#64 = s.regs.get .rsp - 320#64 := by
        simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
      rw [shift]
    rw [loc] at kept
    exact kept.trans (savedUpdateWord call i)

end Crypto.SHA512OneShot.X86_64
