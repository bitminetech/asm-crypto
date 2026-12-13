import Proofs.ChaCha20.RISCV64Stream
import Proofs.ChaCha20.StreamBuffer
import Proofs.HMACSHA256.EncodedByteList

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr Reg CPU)
open Crypto.HMACSHA256.RISCV64 (enteredFrame restoredFrame frameSlot)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.HMACSHA256 (copy_offset_distance)

def streamSetup (s : CPU) : CPU := execute inputSetup (enteredFrame .entry s)

def runXor (s : CPU) : CPU :=
  let start := execute xorEnter s
  execute xorReturn (runChunks ((remainingBytes start + 63) / 64) start)

def savedBase (s : CPU) : Addr := s.reg 2#5 - 176#64 + 64#64

structure XorEntry (s : CPU) : Prop where
  link : (s.reg 1#5).toNat % 2 = 0
  stream : StreamEntry (streamSetup s)
  counterBound : (streamCounter (streamSetup s)).toNat + (remainingBytes (streamSetup s) + 63) / 64 ≤ 2 ^ 32
  stacksKey : ∀ i < 32, 104 ≤ (atByte (s.reg 10#5) i - savedBase s).toNat
  stacksNonce : ∀ i < 12, 104 ≤ (atByte (s.reg 11#5) i - savedBase s).toNat
  stacksSource : ∀ i < (s.reg 15#5).toNat, 104 ≤ (atByte (s.reg 13#5) i - savedBase s).toNat
  savedOutside : ∀ i < 104, remainingBytes (streamSetup s) ≤
    (atByte (savedBase s) i - target (streamSetup s)).toNat

structure XorResult (s out : CPU) : Prop where
  reference : Crypto.Reference.chacha20Xor (readBytes s.mem (s.reg 10#5) 32)
    (UInt32.ofBitVec ((s.reg 12#5).setWidth 32)) (readBytes s.mem (s.reg 11#5) 12)
    (buffer s.mem (s.reg 13#5) (s.reg 15#5).toNat) = .ok (buffer out.mem (s.reg 14#5) (s.reg 15#5).toNat)
  returns : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  status : out.reg 10#5 = 0#64
  exterior : ∀ p, 272 ≤ (p - (s.reg 2#5 - 272#64)).toNat →
    (s.reg 15#5).toNat ≤ (p - s.reg 14#5).toNat → out.mem.cells p = s.mem.cells p

theorem stream_setup_registers (s : CPU) :
    let t := streamSetup s
    t.reg 2#5 = (enteredFrame .entry s).reg 2#5 ∧ t.mem = (enteredFrame .entry s).mem ∧
    streamKey t = s.reg 10#5 ∧ streamNonce t = s.reg 11#5 ∧
    streamCounter t = UInt32.ofBitVec ((s.reg 12#5).setWidth 32) ∧
    source t = s.reg 13#5 ∧ target t = s.reg 14#5 ∧ remainingBytes t = (s.reg 15#5).toNat := by
  simp (config := { decide := true }) [streamSetup, setup_effect, streamKey, streamNonce, streamCounter,
    source, target, remainingBytes, Crypto.HMACSHA256.RISCV64.enteredFrame_reg]

private theorem saved_distances (s : CPU) (i : Nat) (fit : i < 104) :
    96 ≤ (atByte (savedBase s) i - frameBase (streamSetup s)).toNat ∧
    64 ≤ (atByte (savedBase s) i - (streamSetup s).reg 2#5).toNat ∧
    4 ≤ (atByte (savedBase s) i - counterAddress (streamSetup s)).toNat := by
  have stack := (stream_setup_registers s).1.trans (Crypto.HMACSHA256.RISCV64.enteredFrame_sp .entry s)
  change (streamSetup s).reg 2#5 = s.reg 2#5 - 176#64 at stack
  have near : atByte (savedBase s) i = atByte ((streamSetup s).reg 2#5) (64 + i) := by
    rw [stack]
    simp only [savedBase, atByte, BitVec.ofNat_add, BitVec.add_assoc]
  have far : atByte ((streamSetup s).reg 2#5) (64 + i) = atByte (frameBase (streamSetup s)) (160 + i) := by
    simp only [frameBase, atByte, BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [← BitVec.add_assoc (-96#64) 160#64]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [near, far, atByte_delta _ _ (by omega)]
    omega
  · rw [near, atByte_delta _ _ (by omega)]
    omega
  · rw [near, counterAddress]
    change 4 ≤ (atByte ((streamSetup s).reg 2#5) (64 + i) - atByte ((streamSetup s).reg 2#5) 168).toNat
    rw [show atByte ((streamSetup s).reg 2#5) (64 + i) - atByte ((streamSetup s).reg 2#5) 168 =
        BitVec.ofNat 64 (64 + i) - 168#64 by simp [atByte, Crypto.ARM64.Imported.bv_add_sub_add_left]]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 + i < 2 ^ 64)]
    change 4 ≤ (2 ^ 64 - 168 + (64 + i)) % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

private theorem prologue_input (s : CPU) (p : Addr) (n : Nat)
    (apart : ∀ i < n, 104 ≤ (atByte p i - savedBase s).toNat) :
    readBytes (streamSetup s).mem p n = readBytes s.mem p n := by
  rw [(stream_setup_registers s).2.1]
  apply Vector.ext
  intro i hi
  have cell := Crypto.HMACSHA256.RISCV64.enteredFrame_outside .entry s _ (apart i hi)
  simp only [atByte] at cell
  simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, cell]

attribute [local irreducible] execute runChunks

set_option maxHeartbeats 5500000 in
theorem xor_serial (s : CPU) (entry : XorEntry s) : XorResult s (runXor s) := by
  let start := streamSetup s
  let body := runChunks ((remainingBytes start + 63) / 64) start
  have initial : execute xorEnter s = start := enter_effect s
  have work : StreamResult start body := stream_body _ _ rfl entry.stream
  obtain ⟨sp, memory, key, nonce, ctr, source, target, count⟩ := stream_setup_registers s
  have saved (i : Fin 104) :
      let p := body.reg 2#5 + BitVec.ofNat 64 (64 + i.val)
      body.mem.cells p = (enteredFrame .entry s).mem.cells p := by
    dsimp only
    have base : body.reg 2#5 + BitVec.ofNat 64 (64 + i.val) = atByte (savedBase s) i.val := by
      rw [work.stack, sp, Crypto.HMACSHA256.RISCV64.enteredFrame_sp]
      simp only [atByte, savedBase, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    rw [base, ← memory]
    have dist := saved_distances s i.val i.isLt
    exact work.exterior _ dist.1 dist.2.1 dist.2.2 (entry.savedOutside _ i.isLt)
  have ⟨stack, returns, keeps⟩ :=
    Crypto.HMACSHA256.RISCV64.epilogue_restores .entry s (successState body) (by rw [success_sp]; exact work.stack.trans sp) entry.link
      (by intro i; simpa only [success_sp, success_memory] using saved i)
  rw [runXor, initial]
  change XorResult s (execute xorReturn body)
  rw [return_effect]
  refine ⟨?_, returns, stack, keeps, ?_, ?_⟩
  · rw [Crypto.HMACSHA256.RISCV64.restoredFrame_memory, success_memory]
    have reference := buffer_reference start.mem body.mem (streamKey start) (streamNonce start)
      (RISCV64.source start) (RISCV64.target start) (streamCounter start) (remainingBytes start)
      entry.counterBound work.bytes
    rw [key, nonce, ctr, source, target, count, prologue_input _ _ _ entry.stacksKey,
      prologue_input _ _ _ entry.stacksNonce] at reference
    have original : readBytes start.mem (s.reg 13#5) (s.reg 15#5).toNat =
        readBytes s.mem (s.reg 13#5) (s.reg 15#5).toNat := prologue_input _ _ _ entry.stacksSource
    simpa only [buffer, original] using reference
  · simp (config := {decide := true}) [restoredFrame, Crypto.HMACSHA256.RISCV64.readyReturn,
      Crypto.HMACSHA256.RISCV64.reloadSlot, Crypto.HMACSHA256.RISCV64.frameSlots, successState,
      CPU.reg, CPU.put, Crypto.RISCV64.CPU.advance, Crypto.HMACSHA256.RISCV64.setPC, Vector.getElem_set]
  · intro p frame output
    let low := s.reg 2#5 - 272#64
    change 272 ≤ (p - low).toNat at frame
    have scratch : start.reg 2#5 = low + 96#64 := by
      rw [sp, Crypto.HMACSHA256.RISCV64.enteredFrame_sp]
      simp only [low, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    have block : frameBase start = low := by rw [frameBase, scratch, BitVec.add_sub_cancel]
    have slots : savedBase s = low + 160#64 := by
      simp only [savedBase, low, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    have outside : 64 ≤ (p - start.reg 2#5).toNat := by
      rw [scratch, copy_offset_distance p low 96 (by exact Nat.le_trans (by decide) frame)]
      omega
    have far : 96 ≤ (p - frameBase start).toNat := by rw [block]; omega
    have counter : 4 ≤ (p - counterAddress start).toNat := by
      rw [counterAddress, scratch, BitVec.add_assoc]
      change 4 ≤ (p - (low + BitVec.ofNat 64 264)).toNat
      rw [copy_offset_distance p low 264 (by omega)]
      omega
    have result := work.exterior p far outside counter (by rwa [target, count])
    rw [Crypto.HMACSHA256.RISCV64.restoredFrame_memory, success_memory, result, memory]
    apply Crypto.HMACSHA256.RISCV64.enteredFrame_outside
    change 104 ≤ (p - savedBase s).toNat
    rw [slots, copy_offset_distance p low 160 (by exact Nat.le_trans (by decide) frame)]
    omega

end Crypto.ChaCha20.RISCV64
