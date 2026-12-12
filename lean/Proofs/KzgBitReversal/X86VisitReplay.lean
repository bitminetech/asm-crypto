import Proofs.KzgBitReversal.X86ReverseReplay
import Proofs.KzgBitReversal.X86ExchangeReplay

namespace Crypto.KzgBitReversal.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

def ArenaGrants (authority : Authority) (base : Val) (bits stride : Nat) : Prop :=
  ∀ (i : Index bits) j, j < stride / 8 →
    let p := base + BitVec.ofNat 64 (i.val * stride + 8 * j)
    WordGrant authority false p ∧ WordGrant authority true p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem visit_replay {base : Val} {authority : Authority} {bits stride : Nat} (s : Cpu) (i : Index bits)
    (site : s.rip = base + 41#64) (image : loaded x86Instructions base s) (entry : CodeGrants base authority)
    (legal : CodeCanonical base) (live : s.ms = none)
    (bitsFit : bits < 64) (sizeFit : stride < 2 ^ 64) (multiple : stride % 16 = 0)
    (ready : VisitReady stride i s) (allowed : ArenaGrants authority (s.regs.get .rbx) bits stride) :
    ∃ events, Replay x86Instructions base authority s (visitCode stride i) events (execute (visitCode stride i) s) := by
  let initial := execute setupReverse s
  let flipped := execute (reverseCode bits) initial
  let pairedState := execute paired flipped
  obtain ⟨initRegs, initPC, _, initLive⟩ := reverse_setup s live
  have initCount : initial.regs.get .rcx = BitVec.ofNat 64 bits := by
    rw [initRegs, Regs.get_set_same, ready.count]
  have atReverse : initial.rip = base + 50#64 := by rw [initPC, site, BitVec.add_assoc]; rfl
  obtain ⟨_, setup⟩ := fragment_replay reverse_setup_checked site image entry
    (reverse_setup_without_data authority s) initLive
  have imageSetup := keeps_code setup image entry
  obtain ⟨_, reverse⟩ := reverse_replay bits initial atReverse imageSetup entry legal initLive (by omega) initCount
  have imageReverse := keeps_code reverse imageSetup entry
  have endLegal : canonical (initial.rip + 23#64) = true := by
    rw [atReverse, BitVec.add_assoc]
    exact legal 73 (by decide)
  have result := reverse_loop bits initial initLive (by omega) initCount
    (by rw [atReverse]; exact legal 50 (by decide)) endLegal
  have atPair : flipped.rip = base + 73#64 := by rw [result.pc, atReverse, BitVec.add_assoc]; rfl
  have pairLegal : canonical (flipped.rip + 54#64) = true := by
    rw [atPair, BitVec.add_assoc]
    exact legal 127 (by decide)
  obtain ⟨pc, regs, _, active⟩ := paired_effect flipped result.keeps.live pairLegal
  obtain ⟨_, compare⟩ := fragment_replay paired_checked atPair imageReverse entry
    (paired_without_data authority flipped) active
  have imageCompare := keeps_code compare imageReverse entry
  by_cases swaps : i.val < (reversed bits i).val
  · have iFit : i.val < 2 ^ 64 := i.isLt.trans (Nat.pow_lt_pow_right (by decide : 1 < 2) bitsFit)
    have revFit : (reversed bits i).val < 2 ^ 64 :=
      (reversed bits i).isLt.trans (Nat.pow_lt_pow_right (by decide : 1 < 2) bitsFit)
    have rev : flipped.regs.get .r15 = BitVec.ofNat 64 (reversed bits i).val := by
      rw [result.accumulator, initRegs]
      simp (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same, ready.counter]
      change reverseWordLoop bits (BitVec.ofNat 64 i.val) (BitVec.ofNat 64 0) = _
      rw [reverse_word_loop bits i.val 0 iFit, reverseLoop_reference]
    have initialFrame : IndexFrame s initial := by
      constructor <;> rw [initRegs] <;> simp (config := {decide := true}) [Regs.get_set_ne]
    have flippedFrame : IndexFrame initial flipped := by
      constructor <;> exact result.keeps.regs _ (by decide) (by decide) (by decide) (by decide)
    have publicFrame := initialFrame.trans flippedFrame
    have pairedFrame : IndexFrame s pairedState := publicFrame.trans (IndexFrame.from_regs regs)
    have goes : (flipped.regs.get .r14).toNat < (flipped.regs.get .r15).toNat := by
      rw [publicFrame.counter, ready.counter, rev, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt iFit, Nat.mod_eq_of_lt revFit]
      exact swaps
    have addrPC : pairedState.rip = base + 78#64 := by rw [pc, if_pos goes, atPair, BitVec.add_assoc]; rfl
    let positioned := execute addresses pairedState
    obtain ⟨posRegs, posPC, _, posLive⟩ := addresses_effect pairedState active
    obtain ⟨_, addr⟩ := fragment_replay addresses_checked addrPC imageCompare entry
      (addresses_without_data authority pairedState) posLive
    have imageAddresses := keeps_code addr imageCompare entry
    have atExchange : positioned.rip = base + 101#64 := by rw [posPC, addrPC, BitVec.add_assoc]; rfl
    have src : positioned.regs.get .rsi = s.regs.get .rbx + BitVec.ofNat 64 (i.val * stride) := by
      have pointer : pairedState.regs.get .rbx = s.regs.get .rbx := pairedFrame.pointer
      have index : pairedState.regs.get .r14 = BitVec.ofNat 64 i.val := pairedFrame.counter.trans ready.counter
      have size : pairedState.regs.get .r12 = BitVec.ofNat 64 stride := pairedFrame.size.trans ready.size
      rw [posRegs]
      simp (config := {decide := true}) [Regs.get_set_ne, pointer, index, size, BitVec.ofNat_mul]
    have dst : positioned.regs.get .rdi = s.regs.get .rbx + BitVec.ofNat 64 ((reversed bits i).val * stride) := by
      have pointer : pairedState.regs.get .rbx = s.regs.get .rbx := pairedFrame.pointer
      have index : pairedState.regs.get .r15 = BitVec.ofNat 64 (reversed bits i).val := by rw [regs, rev]
      have size : pairedState.regs.get .r12 = BitVec.ofNat 64 stride := pairedFrame.size.trans ready.size
      rw [posRegs]
      simp (config := {decide := true}) [Regs.get_set_ne, pointer, index, size, BitVec.ofNat_mul]
    have count : positioned.regs.get .rcx = BitVec.ofNat 64 (8 * (stride / 8)) := by
      rw [posRegs, Regs.get_set_same, pairedFrame.size, ready.size, show 8 * (stride / 8) = stride by omega]
    have wordGrants : GrantPairs authority positioned (stride / 8) := by
      intro j inside
      rw [src, dst, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact ⟨(allowed i j inside).1, (allowed (reversed bits i) j inside).1,
        (allowed i j inside).2, (allowed (reversed bits i) j inside).2⟩
    obtain ⟨_, swap⟩ := exchange_replay (stride / 8) positioned atExchange imageAddresses entry legal posLive
      (by omega) count wordGrants
    rw [visitCode, if_pos swaps, execute_append, execute_append, execute_append, execute_append]
    exact ⟨_, ((setup.append reverse).append compare).append (addr.append swap)⟩
  · rw [visitCode, if_neg swaps, List.append_nil, execute_append, execute_append]
    exact ⟨_, (setup.append reverse).append compare⟩

end Crypto.KzgBitReversal.X86_64
