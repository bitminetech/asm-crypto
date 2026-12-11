import Proofs.SHA512Final.X86Functional

namespace Crypto.SHA512Final.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.Reference.SHA512Final (Input)
open Crypto.Reference.SHA512Digest (lastPadBlock)
open Crypto.SHA512OneShot (blockFromBytes frameOffset)
open Crypto.X86_64 (byteView byteView_read)
open Crypto.SHA512Blocks.X86_64.Caller (digestCore)
open Crypto.SHA512Block.X86_64 (finalSaved)

private theorem context_outside {base a s input} (entry : ReturnEntry base a s input) (i : Nat)
    (fit : i < 200) :
    let p := s.regs.get .rdi + BitVec.ofNat 64 i
    760 ≤ (p - (s.regs.get .rsp - 760#64)).toNat ∧ ¬(digest s).Contains p := by
  let p := s.regs.get .rdi + BitVec.ofNat 64 i
  have held : (context s).Contains p := caller_region_contains_offset _ entry.contextValid i fit
  exact ⟨caller_outside_delta _ entry.stackValid p (fun hit => entry.stateStack p ⟨held, hit⟩),
    fun hit => entry.digestContext p ⟨hit, held⟩⟩

private theorem stack_gaps (s : Cpu) (p : Val) (gap : 760 ≤ (p - (s.regs.get .rsp - 760#64)).toNat) :
    696 ≤ (p - (s.regs.get .rsp - 760#64)).toNat ∧ 8 ≤ (p - (s.regs.get .rsp - 56#64)).toNat ∧
      8 ≤ (p - (s.regs.get .rsp - 64#64)).toNat := by
  have c (sp : Val) : sp - 56#64 = sp - 760#64 + 704#64 := by bv_omega
  have l (sp : Val) : sp - 64#64 = sp - 760#64 + 696#64 := by bv_omega
  simp only [c, l]
  exact ⟨(by decide : 696 ≤ 760).trans gap,
    frameOffset _ _ 704 760 8 (by decide) (by decide) gap,
    frameOffset _ _ 696 760 8 (by decide) (by decide) gap⟩

set_option maxRecDepth 8192 in
theorem final_count {base a s input} (entry : ReturnEntry base a s input) :
    (done s input).mem.readSize .q (s.regs.get .rdi + 64#64) = input.count := by
  rw [show (done s input).mem = (emitted s input).mem from (restore_final entry).memory]
  refine Eq.trans ?_ (opening entry.toEntry).count
  apply Mem.readN_congr _ _ _ 8
  intro j fit
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add]
  let p := s.regs.get .rdi + BitVec.ofNat 64 (64 + j)
  have within : 64 + j < 200 := by omega
  have safe := context_outside entry _ within
  have gaps := stack_gaps s p safe.1
  exact emitted_keeps_frame entry.toDigestEntry p
    ⟨gaps.1, gaps.2.1, gaps.2.2, stateHashGap _ _ (by omega) within, stateCountGap _ ⟨j, fit⟩⟩ safe.2

set_option maxRecDepth 8192 in
theorem final_buffer {base a s input} (entry : ReturnEntry base a s input) (tail : TailLoaded s input) :
    blockFromBytes (byteView (done s input).mem) (s.regs.get .rdi + 72#64) =
      lastPadBlock (paddingWitness input) := by
  let last := last_dispatch entry.toBorrowEntry
  let core := lastEntry s input
  have place : (Crypto.SHA512Blocks.X86_64.addresses core).data = s.regs.get .rdi + 72#64 := last.placed.geometry.data
  refine Eq.trans ?_ (last_octets entry.toBorrowEntry tail)
  rw [place]
  apply blockFromBytes_congr
  intro j fit
  simp only [byteView_read, BitVec.add_assoc, ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add]
  let p := s.regs.get .rdi + BitVec.ofNat 64 (72 + j)
  have within : 72 + j < 200 := by omega
  have safe := context_outside entry _ within
  have gaps := stack_gaps s p safe.1
  have frame := compression_frame_byte last.placed last.borrow p
    gaps.1 (stateHashGap _ _ (by omega) within)
  exact (congrArg (fun m : Mem => m.read p) (restore_final entry).memory).trans
    ((emit_keeps entry.toDigestEntry p safe.2).trans frame)

end Crypto.SHA512Final.X86_64
