import Proofs.SHA512Update.X86Refill
import Proofs.SHA512Blocks.X86OrdinaryUpdateData

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Blocks.X86_64.Caller (RepairedUpdateAccess RepairedUpdatePath savedRead)
open Crypto.HMACSHA256.X86_64 (savedBase store64_outside)
open Crypto.Poly1305.X86_64 (callerStack enteredCaller caller_enter_execution entered_caller_state)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.X86_64 (byteView byteView_read64)

def described (s : Cpu) := run updateDescriptorCode (updateSaved s)

structure Opening (base : Val) (rights : Authority) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  save : RepairedUpdateAccess base rights s updateSaveCode
  descriptor : RepairedUpdateAccess base rights (updateSaved s) updateDescriptorCode
  offset : ∀ i : Fin 8, 48 ≤ (s.regs.get .rsi + 8#64 + BitVec.ofNat 64 i.val - savedBase s).toNat
  length : ∀ i : Fin 8, 48 ≤ (s.regs.get .rsi + 16#64 + BitVec.ofNat 64 i.val - savedBase s).toNat
  count : ∀ i : Fin 8, 48 ≤ (s.regs.get .rdi + 64#64 + BitVec.ofNat 64 i.val - savedBase s).toNat

structure Described (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + 47#64
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp - 56#64
  context : t.regs.get .rbx = s.regs.get .rdi
  source : t.regs.get .rbp = s.regs.get .rsi + updateOffsetWord s
  count : t.regs.get .r13 = updateCountWord s &&& 127#64
  length : t.regs.get .r12 = updateLengthWord s
  memory : t.mem = (updateSaved s).mem.writeSize .q (s.regs.get .rdi + 64#64)
    (updateCountWord s + updateLengthWord s)

theorem read_qword {left right : Mem} {p : Val}
    (same : ∀ i : Fin 8, left.read (p + BitVec.ofNat 64 i.val) = right.read (p + BitVec.ofNat 64 i.val)) :
    left.readSize .q p = right.readSize .q p := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro i
  exact congrArg (fun b => some (none, b)) (same i)

theorem described_replays {base rights s} (g : Opening base rights s) :
    RepairedUpdatePath base rights s (described s) ∧ Described base s (described s) := by
  let p := updateSaved s
  have saved : p = enteredCaller s 8#64 4 := caller_enter_execution s 8#64 4 g.live
  have frame := entered_caller_state s 8#64 4
  have regs (r : GPR) (ordinary : r ≠ .rsp) : p.regs.get r = s.regs.get r := by
    rw [saved, frame.2.2.1]
    exact Regs.get_set_ne _ _ _ _ ordinary.symm
  have stack : p.regs.get .rsp = s.regs.get .rsp - 56#64 := by
    rw [saved, frame.2.2.1, Regs.get_set_same, callerStack, BitVec.sub_sub]
    rfl
  have live : p.ms = none := by rw [saved, frame.1]; exact g.live
  have pos : p.rip = base + 14#64 := by rw [saved, frame.2.1, g.pc]; rfl
  have offset : updateOffsetWord p = updateOffsetWord s := by
    unfold updateOffsetWord
    rw [regs .rsi (by decide)]
    exact read_qword (fun i => savedRead s g.live _ (g.offset i))
  have count : updateCountWord p = updateCountWord s := by
    unfold updateCountWord
    rw [regs .rdi (by decide)]
    exact read_qword (fun i => savedRead s g.live _ (g.count i))
  have length : updateLengthWord p = updateLengthWord s := by
    unfold updateLengthWord
    rw [regs .rsi (by decide)]
    exact read_qword (fun i => savedRead s g.live _ (g.length i))
  have facts := updateDescriptor_effect p live
  refine ⟨(MachineSeedPath.fragment g.save).trans (MachineSeedPath.fragment g.descriptor),
    ?_, facts.live, facts.stack.trans stack, facts.state.trans (regs .rdi (by decide)), ?_, ?_,
    facts.length.trans length, ?_⟩
  · unfold described
    rw [facts.pc, pos, BitVec.add_assoc]
    rfl
  · exact facts.source.trans (congrArg₂ (· + ·) (regs .rsi (by decide)) offset)
  · exact facts.count.trans (congrArg (· &&& 127#64) count)
  · unfold described
    rw [descriptor_count_memory p live, regs .rdi (by decide), count, length]

theorem described_bytes {base rights s} (g : Opening base rights s) (p : Val)
    (save : 48 ≤ (p - savedBase s).toNat) (count : 8 ≤ (p - (s.regs.get .rdi + 64#64)).toNat) :
    (described s).mem.read p = s.mem.read p := by
  rw [(described_replays g).2.memory]
  exact (store64_outside _ _ _ _ count).trans (savedRead s g.live p save)

end Crypto.SHA512Update.X86_64
