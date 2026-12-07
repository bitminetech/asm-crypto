import Proofs.SHA512Blocks.RISCV64OrdinaryLastCompressor

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText forwardEven)
open Crypto.Keccak256 (byteLength)

private abbrev image := Crypto.SHA512CallerRebindImage.RISCV64.final
private abbrev imageBytes := byteLength image + 2

structure OrdinaryDigestMemory (base : Addr) (s : CPU) : Prop where
  text : CallerText image base imageBytes s
  origin : s.pc = base + 242#64
  even : s.pc.toNat % 2 = 0
  index : s.reg 5#5 = 0#64
  disjoint : DigestDisjoint s
  source : RAMWindow (s.reg 8#5) 64
  output : RAMWindow (s.reg 9#5) 64
  aligned : (s.reg 8#5).toNat % 8 = 0
  read : ∀ i < 8, s.mem.canRead (s.reg 8#5 + wordOffset i) 8 = true
  write : ∀ i < 64, s.mem.canWrite (s.reg 9#5 + BitVec.ofNat 64 i) 1 = true

private theorem digestLoad_data (s : CPU) :
    dataEvents digestLoad s = [.read (s.reg 8#5 + s.reg 5#5) .double] := by
  simp [digestLoad, dataEvents, Crypto.SHA512Block.RISCV64.scalar, Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]

private theorem digestByte_data (s : CPU) : dataEvents digestByte s = [.write (s.reg 28#5) .byte] := by
  simp [digestByte, digestBytePrefix, digestByteTail, countdownCode, dataEvents, Crypto.SHA512Block.RISCV64.scalar,
    Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses]

private theorem digestWord_perm (s : CPU) (n : Nat) (p : Addr) :
    (digestWordRun s n).mem.perm p = s.mem.perm p := by
  induction n with
  | zero => rfl
  | succ n ih => exact (execute_perm digestByte (digestWordRun s n) p).trans ih

set_option maxHeartbeats 1500000 in
private theorem digest_perm (s : CPU) (n : Nat) (p : Addr) : (emitDigest s n).mem.perm p = s.mem.perm p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let word := emitDigest s n
    let loaded := execute digestLoad word
    let stored := digestWordRun loaded 8
    change (execute digestAdvance stored).mem.perm p = s.mem.perm p
    exact (execute_perm digestAdvance stored p).trans
      ((digestWord_perm loaded 8 p).trans ((execute_perm digestLoad word p).trans ih))

set_option maxHeartbeats 1500000 in
private theorem digest_keeps_read (s : CPU) (n : Nat) (p : Addr) (w : Nat)
    (h : s.mem.canRead p w = true) : (emitDigest s n).mem.canRead p w = true := by
  have octets (u : CPU) (j : Nat) (read : u.mem.canRead p w = true) :
      (digestWordRun u j).mem.canRead p w = true := by
    induction j with
    | zero => exact read
    | succ j ih => exact (execute_grants digestByte (digestWordRun u j) p w).2 ih
  induction n with
  | zero => exact h
  | succ n ih =>
    let word := emitDigest s n
    let loaded := execute digestLoad word
    let stored := digestWordRun loaded 8
    change (execute digestAdvance stored).mem.canRead p w = true
    exact (execute_grants digestAdvance stored p w).2
      (octets loaded 8 ((execute_grants digestLoad word p w).2 ih))

structure DigestWordAccess (base : Addr) (s : CPU) where
  access : DigestWordPlacement s
  text : CallerText image base imageBytes (emitDigestWord s)

private theorem zeroPc (a : Addr) : a + 0#64 = a := BitVec.add_zero a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem digestWord_fromMemory {base : Addr} {s : CPU} (entry : OrdinaryDigestMemory base s)
    (i : Fin 8) (text : CallerText image base imageBytes (emitDigest s i.val)) :
    DigestWordAccess base (emitDigest s i.val) := by
  let current := emitDigest s i.val
  let loaded := execute digestLoad current
  let octets := digestWordRun loaded 8
  have prev := emitDigest_effect s entry.index entry.disjoint i.val (by omega)
  have curPC : current.pc = base + 242#64 := by
    rw [show current.pc = _ from prev.pc, if_pos i.isLt, BitVec.add_zero, entry.origin]
  have curEven : current.pc.toNat % 2 = 0 := by rw [curPC, ← entry.origin]; exact entry.even
  have loadSplit : image.take 81 ++ digestLoadImage ++ image.drop 86 = image := by decide +kernel
  have readGrant (a : Access) (m : a ∈ dataEvents digestLoad current) :
      a.permitted current.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [digestLoad_data, List.mem_singleton] at m
    subst a
    rw [show current.reg 8#5 = _ from prev.context, show current.reg 5#5 = _ from prev.index]
    have fit := i.isLt
    have ia : (wordOffset i.val).toNat % 8 = 0 := by rw [wordOffset, BitVec.toNat_ofNat]; omega
    simp only [Access.permitted, Width.bytes, Access.span, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨aligned_add _ _ entry.aligned ia, digest_keeps_read s i.val _ 8 (entry.read i.val fit)⟩,
      entry.source.offset (k := 8 * i.val) (size := 8) (by omega) (by decide)⟩
  have load : SegmentAccess digestLoadImage digestLoad current loaded :=
    segmentFromLoadedText base (image.take 81) digestLoadImage (image.drop 86) digestLoad curPC curEven
      (by rw [loadSplit]; exact text.loaded) imageBytes text.ram text.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (fun a h => (readGrant a h).1) (fun a h => (readGrant a h).2)
  have loadText := text.segment load (by decide +kernel) rfl
  have loadedView := digestLoad_effect current
  have loadedPC : loaded.pc = base + 258#64 := by
    rw [show loaded.pc = _ from loadedView.pc, curPC, BitVec.add_assoc]
    rfl
  have loadedEven : loaded.pc.toNat % 2 = 0 := by
    rw [show loaded.pc = _ from loadedView.pc]
    exact forwardEven current.pc 16 curEven (by decide)
  have byteStep (j : Nat) (fit : j < 8) (atByte : CallerText image base imageBytes (digestWordRun loaded j)) :
      SegmentAccess digestByteImage digestByte (digestWordRun loaded j) (execute digestByte (digestWordRun loaded j)) := by
    let here := digestWordRun loaded j
    have byte := digestWord_effect loaded loadedView.count j (by omega)
    have cursor : here.pc = loaded.pc := by
      rw [show here.pc = _ from byte.pc, if_pos fit, BitVec.add_zero]
    have byteSplit : image.take 86 ++ digestByteImage ++ image.drop 91 = image := by decide +kernel
    have offset : here.reg 28#5 = s.reg 9#5 + BitVec.ofNat 64 (8 * i.val + (7 - j)) := by
      rw [show here.reg 28#5 = _ from byte.cursor, show loaded.reg 28#5 = _ from loadedView.cursor,
        show current.reg 9#5 = _ from prev.output, show current.reg 5#5 = _ from prev.index,
        BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
      have delta : 7#64 + -BitVec.ofNat 64 j = BitVec.ofNat 64 (7 - j) :=
        (show ∀ k : Fin 8, 7#64 + -BitVec.ofNat 64 k.val = BitVec.ofNat 64 (7 - k.val) by decide +kernel) ⟨j, fit⟩
      rw [delta, ← BitVec.ofNat_add]
    have writeGrant (a : Access) (m : a ∈ dataEvents digestByte here) :
        a.permitted here.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
      rw [digestByte_data, List.mem_singleton] at m
      subst a
      have same (p : Addr) : here.mem.perm p = s.mem.perm p :=
        (digestWord_perm loaded j p).trans ((execute_perm digestLoad current p).trans (digest_perm s i.val p))
      simp only [Access.permitted, Width.bytes, Access.span, Nat.mod_one, beq_self_eq_true, Bool.true_and, offset]
      change here.mem.allPerm (fun p => p.w && !p.x) _ 1 = true ∧ _
      rw [allPerm_eq_of_perm same]
      exact ⟨entry.write _ (by have := i.isLt; omega),
        entry.output.offset (k := 8 * i.val + (7 - j)) (size := 1) (by have := i.isLt; omega) (by decide)⟩
    exact segmentFromLoadedText base (image.take 86) digestByteImage (image.drop 91) digestByte
      (cursor.trans loadedPC) (cursor.symm ▸ loadedEven) (by rw [byteSplit]; exact atByte.loaded) imageBytes atByte.ram atByte.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (fun a h => (writeGrant a h).1) (fun a h => (writeGrant a h).2)
  have byteText (n : Nat) (fit : n ≤ 8) : CallerText image base imageBytes (digestWordRun loaded n) := by
    induction n with
    | zero => exact loadText
    | succ n ih =>
      have now := ih (by omega)
      exact now.segment (byteStep n (by omega) now) (by decide +kernel) rfl
  have octetsText := byteText 8 (by decide)
  have octetView := digestWord_effect loaded loadedView.count 8 (by decide)
  have octetPC : octets.pc = base + 274#64 := by
    rw [show octets.pc = _ from octetView.pc, loadedPC]
    rw [if_neg (by decide : ¬ (8 : Nat) < 8), BitVec.add_assoc]
    rfl
  have octetEven : octets.pc.toNat % 2 = 0 := by
    rw [show octets.pc = _ from octetView.pc, if_neg (by decide : ¬ (8 : Nat) < 8)]
    exact forwardEven loaded.pc 16 loadedEven (by decide)
  have advanceSplit : image.take 91 ++ digestAdvanceImage ++ image.drop 94 = image := by decide +kernel
  have advance : SegmentAccess digestAdvanceImage digestAdvance octets (execute digestAdvance octets) :=
    segmentFromLoadedText base (image.take 91) digestAdvanceImage (image.drop 94) digestAdvance octetPC octetEven
      (by rw [advanceSplit]; exact octetsText.loaded) imageBytes octetsText.ram octetsText.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  exact ⟨⟨load, fun j => byteStep j.val j.isLt (byteText j.val (by omega)), advance⟩,
    octetsText.segment advance (by decide +kernel) rfl⟩

set_option maxRecDepth 8192 in
theorem ordinaryDigest_fromMemory {base : Addr} {s : CPU} (entry : OrdinaryDigestMemory base s) :
    DigestPlacement s ∧ CallerText image base imageBytes (emitDigest s 8) := by
  have text (n : Nat) (fit : n ≤ 8) : CallerText image base imageBytes (emitDigest s n) := by
    induction n with
    | zero => exact entry.text
    | succ n ih => exact (digestWord_fromMemory entry ⟨n, by omega⟩ (ih (by omega))).text
  exact ⟨⟨fun i => (digestWord_fromMemory entry i (text i.val (by omega))).access⟩, text 8 (by decide)⟩

end Crypto.SHA512Blocks.RISCV64.Caller
