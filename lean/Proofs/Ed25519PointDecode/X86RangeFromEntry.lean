import Proofs.Ed25519PointDecode.X86Reject
import Proofs.Ed25519PointEncode.ARM64MultiplyCall

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (callerStack enteredCaller caller_enter_execution entered_caller_state)
open Crypto.HMACSHA256.X86_64 (pushedMemory frame_saved_memory frame_saved_outside savedBase savedOffset
  frame_saved_word returnCode store64_outside)
open Crypto.X86_64 (savedReg)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset address_delta)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices)

def frameArea (s : Cpu) : Region := ⟨callerStack s 360#64, 408⟩
def savedArea (s : Cpu) : Region := ⟨savedBase s, 48⟩
def inputArea (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def ordinateArea (s : Cpu) : Region := ⟨(frameArea s).base, 32⟩

def savedFrame (s : Cpu) : Cpu := run saveFrame s

theorem savedFrame_shape (s : Cpu) (live : s.ms = none) :
    (savedFrame s).rip = s.rip + 17#64 ∧ (savedFrame s).ms = none ∧
    (savedFrame s).regs = s.regs.set .rsp (frameArea s).base ∧
    (savedFrame s).mem = pushedMemory s 6 := by
  rw [show savedFrame s = enteredCaller s 360#64 7 from caller_enter_execution s 360#64 7 live]
  obtain ⟨alive, pc, regs, mem⟩ := entered_caller_state s 360#64 7
  exact ⟨pc, alive.trans live, regs, mem⟩

theorem savedArea_slice (s : Cpu) : savedArea s = slice (frameArea s) 360 48 := by
  unfold savedArea slice frameArea callerStack savedBase
  congr 1
  bv_omega

theorem savedFrame_frame (s : Cpu) (live : s.ms = none) (frame : (frameArea s).Valid)
    (p : Val) (outside : ¬ (savedArea s).Contains p) : (savedFrame s).mem.read p = s.mem.read p := by
  have valid : (savedArea s).Valid := by
    rw [savedArea_slice]
    exact slice_valid frame (by change 360 + 48 ≤ 408; decide) (by decide)
  rw [(savedFrame_shape s live).2.2.2, ← frame_saved_memory .entry]
  exact frame_saved_outside .entry s p (caller_outside_delta _ valid p outside)

def canonicalInteger (s : Cpu) : Nat :=
  let ptr := s.regs.get .rdi
  assemble (s.mem.readSize .q ptr).toNat (s.mem.readSize .q (ptr + 8#64)).toNat
    (s.mem.readSize .q (ptr + 16#64)).toNat (s.mem.readSize .q (ptr + 24#64)).toNat

theorem savedFrame_integer (s : Cpu) (live : s.ms = none) (frame : (frameArea s).Valid)
    (input : (inputArea s).Valid) (disjoint : (frameArea s).Disjoint (inputArea s)) :
    canonicalInteger (savedFrame s) = canonicalInteger s := by
  have ptr : (savedFrame s).regs.get .rdi = s.regs.get .rdi := by
    rw [(savedFrame_shape s live).2.2.1, Regs.get_set_ne _ _ _ _ (by decide)]
  have word (i : Fin 4) :
      (savedFrame s).mem.readSize .q (s.regs.get .rdi + BitVec.ofNat 64 (8 * i.val)) =
        s.mem.readSize .q (s.regs.get .rdi + BitVec.ofNat 64 (8 * i.val)) := by
    apply Mem.readN_congr
    intro j fit
    change j < 8 at fit
    have here : (inputArea s).Contains
        ((s.regs.get .rdi + BitVec.ofNat 64 (8 * i.val)) + BitVec.ofNat 64 j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ input _ (by change 8 * i.val + j < 32; have := i.isLt; omega)
    apply savedFrame_frame s live frame
    intro saved
    rw [savedArea_slice] at saved
    exact disjoint _ ⟨slice_inside frame (by change 360 + 48 ≤ 408; decide) (by decide) _ saved, here⟩
  simp only [canonicalInteger, ptr]
  have equal (o : Nat) (i : Fin 4) (io : 8 * i.val = o) :
      (savedFrame s).mem.readSize .q (s.regs.get .rdi + BitVec.ofNat 64 o) =
      s.mem.readSize .q (s.regs.get .rdi + BitVec.ofNat 64 o) := io ▸ word i
  rw [show (savedFrame s).mem.readSize .q (s.regs.get .rdi) = _ by
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using equal 0 0 rfl,
    equal 8 1 rfl, equal 16 2 rfl, equal 24 3 rfl]

theorem rangeFromEntry_effect (s : Cpu) (live : s.ms = none) (frame : (frameArea s).Valid)
    (input : (inputArea s).Valid) (disjoint : (frameArea s).Disjoint (inputArea s))
    (pass : canonical (s.rip + 96#64) = true) (fail : canonical (s.rip + 1031#64) = true) :
    let prepared := preparedInput (savedFrame s)
    (prepared.regs.get .rbp).toNat = canonicalInteger s / 2 ^ 255 ∧
    (runRange prepared).rip =
      s.rip + (if PointEncode.prime ≤ canonicalInteger s % 2 ^ 255 then 1031#64 else 96#64) ∧
    (runRange prepared).mem = prepared.mem ∧ (runRange prepared).ms = none ∧
    (runRange prepared).regs.get .rsp = (frameArea s).base := by
  obtain ⟨pc, ready, regs, _⟩ := savedFrame_shape s live
  have h := preparedInput_range (savedFrame s) ready
    (by simpa only [pc, BitVec.add_assoc, BitVec.reduceAdd] using pass)
    (by simpa only [pc, BitVec.add_assoc, BitVec.reduceAdd] using fail)
  change ((preparedInput (savedFrame s)).regs.get .rbp).toNat =
      canonicalInteger (savedFrame s) / 2 ^ 255 ∧
    (runRange (preparedInput (savedFrame s))).rip = (savedFrame s).rip + (if PointEncode.prime ≤
      canonicalInteger (savedFrame s) % 2 ^ 255 then 1014#64 else 79#64) ∧ _ at h
  rw [savedFrame_integer s live frame input disjoint, pc] at h
  refine ⟨h.1, ?_, h.2.2.1, h.2.2.2.1, ?_⟩
  · rw [h.2.1]
    split <;> simp only [BitVec.add_assoc, BitVec.reduceAdd]
  · rw [h.2.2.2.2, regs, Regs.get_set_same]

private theorem localStoreDistance (base p : Val) (offset : Nat) (fit : offset ≤ 24)
    (outside : 32 ≤ (p - base).toNat) : 8 ≤ (p - (base + BitVec.ofNat 64 offset)).toNat := by
  rw [← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : offset < 2^64)]
  have limit := (p - base).isLt
  have shift : 2^64 - offset + (p - base).toNat =
      ((p - base).toNat - offset) + 2^64 := by omega
  rw [shift, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

theorem preparedInput_frame (s : Cpu) (live : s.ms = none) (p : Val)
    (outside : 32 ≤ (p - (frameArea s).base).toNat) :
    (preparedInput (savedFrame s)).mem.read p = (savedFrame s).mem.read p := by
  let initial := savedFrame s
  let ready := run readInput initial
  let sign := run separateSign ready
  have before := (savedFrame_shape s live).2
  obtain ⟨_, stack, _, _, _, _, _, mem, readyLive⟩ := readInput_effect initial before.1
  obtain ⟨_, signSP, _, _, _, _, _, _, signMem, signLive⟩ := separateSign_effect ready readyLive
  obtain ⟨_, _, _, writes⟩ := writeOrdinate_effect sign signLive
  have base : sign.regs.get .rsp = (frameArea s).base := by
    rw [signSP, stack, before.2.1, Regs.get_set_same]
  change (run writeOrdinate sign).mem.read p = initial.mem.read p
  rw [writes, base]
  have remove (m : Mem) (off : Nat) (fit : off ≤ 24) (word : Val) :
      (m.writeSize .q ((frameArea s).base + BitVec.ofNat 64 off) word).read p = m.read p :=
    store64_outside _ _ _ _ (localStoreDistance _ _ _ fit outside)
  rw [remove _ 24 (by decide), remove _ 16 (by decide), remove _ 8 (by decide)]
  rw [show (frameArea s).base = (frameArea s).base + BitVec.ofNat 64 0 by simp, remove _ 0 (by decide)]
  rw [signMem, mem]

theorem frameWordKept (s : Cpu) (live : s.ms = none) (offset : Nat)
    (lo : 32 ≤ offset) (hi : offset + 8 ≤ 416) :
    (preparedInput (savedFrame s)).mem.readSize .q ((frameArea s).base + BitVec.ofNat 64 offset) =
      (savedFrame s).mem.readSize .q ((frameArea s).base + BitVec.ofNat 64 offset) := by
  apply Mem.readN_congr
  intro j fit
  change j < 8 at fit
  apply preparedInput_frame s live
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, address_delta, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : offset + j < 2^64)]
  omega

theorem rangeRejectedFromEntry_effect (s : Cpu) (live : s.ms = none) (frame : (frameArea s).Valid)
    (input : (inputArea s).Valid) (disjoint : (frameArea s).Disjoint (inputArea s))
    (pass : canonical (s.rip + 96#64) = true) (fail : canonical (s.rip + 1031#64) = true)
    (linkCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (outOfRange : PointEncode.prime ≤ canonicalInteger s % 2 ^ 255) :
    let checked := runRange (preparedInput (savedFrame s))
    let out := run (rejectStatus ++ returnCode 360#64 7) checked
    checked.rip = s.rip + 1031#64 ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    out.regs.get .rax = 5#64 ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
    ∀ p, ¬ (frameArea s).Contains p → out.mem.read p = s.mem.read p := by
  let checked := runRange (preparedInput (savedFrame s))
  obtain ⟨_, pc, memory, awake, stack⟩ := rangeFromEntry_effect s live frame input disjoint pass fail
  have linkAddr : (frameArea s).base + 360#64 + 48#64 = s.regs.get .rsp := by
    unfold frameArea callerStack
    bv_omega
  have originalLink : checked.mem.readSize .q (checked.regs.get .rsp + 360#64 + 48#64) =
      s.mem.readSize .q (s.regs.get .rsp) := by
    rw [memory, stack, BitVec.add_assoc]
    change (preparedInput (savedFrame s)).mem.readSize .q ((frameArea s).base + BitVec.ofNat 64 408) = _
    rw [frameWordKept s live 408 (by decide) (by decide)]
    have address : (frameArea s).base + BitVec.ofNat 64 408 = s.regs.get .rsp := by
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using linkAddr
    rw [address]
    apply Mem.readN_congr
    intro j fit
    change j < 8 at fit
    have delta : 48 ≤ (s.regs.get .rsp + BitVec.ofNat 64 j - savedBase s).toNat := by
      have e : s.regs.get .rsp + BitVec.ofNat 64 j - savedBase s = 48#64 + BitVec.ofNat 64 j := by
        unfold savedBase
        bv_omega
      rw [e, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 + j < 2^64)]
      omega
    rw [(savedFrame_shape s live).2.2.2, ← frame_saved_memory .entry]
    exact frame_saved_outside .entry s _ delta
  obtain ⟨returned, unchanged, running, fullStatus, sp, regs⟩ :=
    rejectReturn_effect checked awake (originalLink.symm ▸ linkCanonical)
  refine ⟨by simpa only [if_pos outOfRange] using pc, returned.trans originalLink,
    fullStatus, ?_, running, ?_, ?_⟩
  · rw [sp, stack]
    unfold frameArea callerStack
    bv_omega
  · intro i
    rw [regs i, memory, stack, BitVec.add_assoc, ← BitVec.ofNat_add]
    have slot : 360 + savedOffset i + 8 ≤ 416 := by unfold savedOffset; omega
    change (preparedInput (savedFrame s)).mem.readSize .q
      ((frameArea s).base + BitVec.ofNat 64 (360 + savedOffset i)) = _
    rw [frameWordKept s live _ (by omega) slot]
    have addr : (frameArea s).base + BitVec.ofNat 64 (360 + savedOffset i) =
        savedBase s + BitVec.ofNat 64 (savedOffset i) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      unfold frameArea callerStack savedBase
      bv_omega
    rw [addr, (savedFrame_shape s live).2.2.2, ← frame_saved_memory .entry]
    exact frame_saved_word .entry s i
  · intro p away
    rw [unchanged, memory]
    have outside := caller_outside_delta _ frame p away
    exact (preparedInput_frame s live p (by change 408 ≤ _ at outside; omega)).trans
      (savedFrame_frame s live frame p (fun hit => away
        (slice_inside frame (by change 360 + 48 ≤ 408; decide) (by decide) _
          (savedArea_slice s ▸ hit))))

end Crypto.Ed25519.PointDecode.X86_64
