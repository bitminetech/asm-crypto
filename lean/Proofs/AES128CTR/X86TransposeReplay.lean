import Proofs.AES128CTR.X86TransposeSequence
import Proofs.AES128CTR.X86Fragments
import Proofs.Poly1305.X86BlocksAccess

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataPermitted move move_effect)

def bitslicePC (base : Val) (offset : Nat) : Val := base + BitVec.ofNat 64 (bitsliceOffset + offset)

theorem bitslice_at (base : Val) (offset : Nat) :
    bitslicePC base offset = CtrRoutine.bitslice.address base + BitVec.ofNat 64 offset := by
  unfold bitslicePC CtrRoutine.address
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

private theorem pc_add (base : Val) (offset bytes : Nat) :
    bitslicePC base offset + BitVec.ofNat 64 bytes = bitslicePC base (offset + bytes) := by
  simp only [bitslicePC, BitVec.ofNat_add, BitVec.add_assoc]

private theorem run_append (first second : List Instr) (s : Cpu) :
    execute (first ++ second) s = execute second (execute first s) := by
  simp only [execute, List.foldl_append]

private theorem swap_data (a : Authority) (s : Cpu) (left right : GPR) (distance : BitVec 8) (disp : Val)
    (live : s.ms = none) (count : Flags.shiftCount .q distance ≠ 0)
    (allowed : DataPermitted a ⟨false, s.rip + 17#64 + disp, 8⟩) :
    DataGrants a (swapMove left right distance disp) s := by
  refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩,
    ⟨[⟨false, s.rip + 17#64 + disp, 8⟩], ?_, ?_⟩,
    ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, True.intro⟩
  · change ctrAccesses (step (bitXor .rax right) (step (bitShift .shr distance) (step (move .rax left) s))) (maskAnd disp) = _
    rw [move_effect _ _ _ live, bitShift, step_shift_reg_nonzero _ _ _ _ (by exact live) count,
      bitXor, step_xor_reg_reg _ _ _ (by exact live)]
    simp [maskAnd, maskOperand, ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, BitVec.add_assoc]
  · intro observation seen
    obtain rfl := List.mem_singleton.mp seen
    exact allowed

set_option maxRecDepth 8192 in
theorem bit_swap_checked (i : Fin 8) (phase : Fin 3) :
    checkFragment .bitslice (bitSwapOffset i phase) (bitSwapCode i phase) = true := by
  fin_cases i <;> fin_cases phase <;> decide +kernel

set_option maxRecDepth 8192 in
theorem byte_swap_checked (inverse : Bool) (i : Fin 12) :
    checkFragment .bitslice (byteMoveOffset inverse i) (byteMoveCode inverse i) = true := by
  cases inverse <;> fin_cases i <;> decide +kernel

private theorem bit_data (base : Val) (a : Authority) (s : Cpu) (i : Fin 8) (phase : Fin 3)
    (live : s.ms = none) (pc : s.rip = bitslicePC base (bitSwapOffset i phase))
    (read : DataPermitted a ⟨false, base + BitVec.ofNat 64 (bitMaskOffset phase), 8⟩) :
    DataGrants a (bitSwapCode i phase) s := by
  unfold bitSwapCode
  refine swap_data _ _ _ _ _ _ live (by fin_cases phase <;> decide +kernel) ?_
  rw [pc, bitslicePC, BitVec.add_assoc base, BitVec.add_assoc base, show 17#64 = BitVec.ofNat 64 17 from rfl,
    ← BitVec.ofNat_add, (bit_swap_bound i phase).2]
  exact read

private theorem byte_data (base : Val) (a : Authority) (s : Cpu) (inverse : Bool) (i : Fin 12)
    (live : s.ms = none) (pc : s.rip = bitslicePC base (byteMoveOffset inverse i))
    (read : DataPermitted a ⟨false, base + BitVec.ofNat 64 (byteMaskOffset i), 8⟩) :
    DataGrants a (byteMoveCode inverse i) s := by
  unfold byteMoveCode
  refine swap_data _ _ _ _ _ _ live (by fin_cases i <;> decide +kernel) ?_
  rw [pc, bitslicePC, BitVec.add_assoc base, BitVec.add_assoc base, show 17#64 = BitVec.ofNat 64 17 from rfl,
    ← BitVec.ofNat_add, (byte_swap_bound inverse i).2]
  exact read

set_option maxRecDepth 8192 in
private theorem bit_swap_native (base : Val) (a : Authority) (s : Cpu) (i : Fin 8) (phase : Fin 3)
    (live : s.ms = none) (pc : s.rip = bitslicePC base (bitSwapOffset i phase))
    (read : DataPermitted a ⟨false, base + BitVec.ofNat 64 (bitMaskOffset phase), 8⟩)
    (mask : s.mem.readSize .q (base + BitVec.ofNat 64 (bitMaskOffset phase)) = swapMask phase)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (observations (bitSwapCode i phase) s) (execute (bitSwapCode i phase) s) := by
  have status := (native_bit_swap_effect s base i phase live pc mask).2.2.2.2
  exact fragment_observed (bit_swap_checked i phase) (pc.trans (bitslice_at base _)) code entry (bit_data base a s i phase live pc read) status

set_option maxRecDepth 8192 in
private theorem transpose_word_native (base : Val) (a : Authority) (s : Cpu) (i : Fin 8)
    (live : s.ms = none) (pc : s.rip = bitslicePC base (bitSwapOffset i 0))
    (read : ∀ ph : Fin 3, DataPermitted a ⟨false, base + BitVec.ofNat 64 (bitMaskOffset ph), 8⟩)
    (masks : ∀ ph : Fin 3, s.mem.readSize .q (base + BitVec.ofNat 64 (bitMaskOffset ph)) = swapMask ph)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (observations (transposeWordCode i) s) (execute (transposeWordCode i) s) := by
  let first := execute (bitSwapCode i 0) s
  let second := execute (bitSwapCode i 1) first
  have one := bit_swap_native base a s i 0 live pc (read 0) (masks 0) code entry
  obtain ⟨_, _, mem1, pos1, active1⟩ := native_bit_swap_effect s base i 0 live pc (masks 0)
  have pc1 : first.rip = bitslicePC base (bitSwapOffset i 1) := by
    rw [show first.rip = _ from pos1, pc, pc_add]
    rfl
  have mask1 : first.mem.readSize .q (base + BitVec.ofNat 64 (bitMaskOffset 1)) = swapMask 1 := by rw [mem1]; exact masks 1
  have two := bit_swap_native base a first i 1 active1 pc1 (read 1) mask1 (one.keeps_code entry code) entry
  obtain ⟨_, _, mem2, pos2, active2⟩ := native_bit_swap_effect first base i 1 active1 pc1 mask1
  have pc2 : second.rip = bitslicePC base (bitSwapOffset i 2) := by
    rw [show second.rip = _ from pos2, pc1, pc_add]
    simp only [bitSwapOffset, Fin.val_one, Nat.mul_one, Nat.add_assoc]
    rfl
  have mask2 : second.mem.readSize .q (base + BitVec.ofNat 64 (bitMaskOffset 2)) = swapMask 2 := by rw [mem2, mem1]; exact masks 2
  have front := one.append two
  have three := bit_swap_native base a second i 2 active2 pc2 (read 2) mask2 (front.keeps_code entry code) entry
  simp only [transposeWordCode, run_append, observations_append]
  exact front.append three

set_option maxRecDepth 8192 in
theorem bit_sequence_observed (base : Val) (a : Authority) (s : Cpu) (n : Nat) (fit : n ≤ 8)
    (live : s.ms = none) (pc : s.rip = bitslicePC base 0x174)
    (read : ∀ ph : Fin 3, DataPermitted a ⟨false, base + BitVec.ofNat 64 (bitMaskOffset ph), 8⟩)
    (masks : ∀ ph : Fin 3, s.mem.readSize .q (base + BitVec.ofNat 64 (bitMaskOffset ph)) = swapMask ph)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (observations (bitSequenceCode n) s) (execute (bitSequenceCode n) s) ∧
      (observations (bitSequenceCode n) s).length = 21 * n := by
  induction n with
  | zero => exact ⟨.nil s, rfl⟩
  | succ n ih =>
    let prior := execute (bitSequenceCode n) s
    let i : Fin 8 := ⟨n, by omega⟩
    obtain ⟨front, headSize⟩ := ih (by omega)
    obtain ⟨_, _, mem, position, active⟩ := bit_sequence_effect s base n (by omega) live pc masks
    have start : prior.rip = bitslicePC base (bitSwapOffset i 0) := by
      rw [show prior.rip = _ from position, pc, pc_add]
      simp only [bitSwapOffset, i, Fin.val_zero, Nat.mul_zero, Nat.add_zero]
    have back := transpose_word_native base a prior i active start read
      (fun ph => by rw [mem]; exact masks ph) (front.keeps_code entry code) entry
    rw [bit_sequence_next n (by omega), run_append, observations_append]
    have size : (observations (transposeWordCode i) prior).length = 21 := by
      rw [observations_length]
      exact (by decide +kernel : ∀ j : Fin 8, (transposeWordCode j).length = 21) i
    exact ⟨front.append back, by rw [List.length_append, headSize, size, Nat.mul_succ]⟩

set_option maxRecDepth 8192 in
theorem byte_sequence_observed (base : Val) (a : Authority) (s : Cpu) (inverse : Bool) (n : Nat) (fit : n ≤ 12)
    (live : s.ms = none) (pc : s.rip = bitslicePC base (if inverse then 0x30 else 0x405))
    (read : ∀ i : Fin 12, DataPermitted a ⟨false, base + BitVec.ofNat 64 (byteMaskOffset i), 8⟩)
    (masks : ∀ i : Fin 12, s.mem.readSize .q (base + BitVec.ofNat 64 (byteMaskOffset i)) = (byteSwapAt i).mask)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (observations (byteSequenceCode inverse n) s) (execute (byteSequenceCode inverse n) s) ∧
      (observations (byteSequenceCode inverse n) s).length = 7 * n := by
  induction n with
  | zero => exact ⟨.nil s, rfl⟩
  | succ n ih =>
    let prior := execute (byteSequenceCode inverse n) s
    let i : Fin 12 := ⟨n, by omega⟩
    obtain ⟨front, headSize⟩ := ih (by omega)
    obtain ⟨_, _, mem, position, active⟩ := byte_sequence_effect s base inverse n (by omega) live pc masks
    have start : prior.rip = bitslicePC base (byteMoveOffset inverse i) := by
      rw [show prior.rip = _ from position, pc, pc_add]
      rfl
    have mask : prior.mem.readSize .q (base + BitVec.ofNat 64 (byteMaskOffset i)) = (byteSwapAt i).mask := by rw [mem]; exact masks i
    have status := (byte_swap_effect prior base inverse i active start mask).2.2.2.2
    have back := fragment_observed (byte_swap_checked inverse i) (start.trans (bitslice_at base _))
      (front.keeps_code entry code) entry (byte_data base a prior inverse i active start (read i)) status
    have size : (observations (byteMoveCode inverse i) prior).length = 7 := by rw [observations_length]; rfl
    rw [byte_sequence_next inverse n (by omega), run_append, observations_append]
    exact ⟨front.append back, by rw [List.length_append, headSize, size, Nat.mul_succ]⟩

theorem bit_sequence_native (base : Val) (a : Authority) (s : Cpu) (n : Nat) (fit : n ≤ 8)
    (live : s.ms = none) (pc : s.rip = bitslicePC base 0x174)
    (read : ∀ ph : Fin 3, DataPermitted a ⟨false, base + BitVec.ofNat 64 (bitMaskOffset ph), 8⟩)
    (masks : ∀ ph : Fin 3, s.mem.readSize .q (base + BitVec.ofNat 64 (bitMaskOffset ph)) = swapMask ph)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    ∃ events, CtrNativeRun base a s events (execute (bitSequenceCode n) s) ∧ events.length = 21 * n :=
  ⟨_, bit_sequence_observed base a s n fit live pc read masks code entry⟩

theorem byte_sequence_native (base : Val) (a : Authority) (s : Cpu) (inverse : Bool) (n : Nat) (fit : n ≤ 12)
    (live : s.ms = none) (pc : s.rip = bitslicePC base (if inverse then 0x30 else 0x405))
    (read : ∀ i : Fin 12, DataPermitted a ⟨false, base + BitVec.ofNat 64 (byteMaskOffset i), 8⟩)
    (masks : ∀ i : Fin 12, s.mem.readSize .q (base + BitVec.ofNat 64 (byteMaskOffset i)) = (byteSwapAt i).mask)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    ∃ events, CtrNativeRun base a s events (execute (byteSequenceCode inverse n) s) ∧ events.length = 7 * n :=
  ⟨_, byte_sequence_observed base a s inverse n fit live pc read masks code entry⟩

end Crypto.AES128CTR.X86_64
