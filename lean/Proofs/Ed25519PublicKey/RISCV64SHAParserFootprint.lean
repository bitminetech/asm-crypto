import Proofs.Poly1305.RISCV64AeadGatePath
import Proofs.Ed25519PublicKey.RISCV64SharedText
import Proofs.SHA512Block.RISCV64InputSail

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64

private def inputReadEvents (src : Addr) : Nat → List Access
  | 0 => []
  | n + 1 => .read src .byte :: inputReadEvents (src + 1#64) n

private theorem oneByte_data (s : CPU) : dataEvents byteIteration s = [.read (s.reg 11#5) .byte] := by
  simp [byteIteration, dataEvents_append, absorbByteCode, dataEvents, Crypto.SHA512Block.RISCV64.scalar,
    Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, byteBackEdge]

set_option maxRecDepth 8192 in
private theorem oneByte_cursor (s : CPU) :
    (execute byteIteration s).reg 11#5 = s.reg 11#5 + 1#64 := by
  let before := execute absorbByteCode s
  have same : execute byteIteration s = byteBackEdge.step before := by
    rw [byteIteration, execute_append]
    rfl
  rw [same]
  have kept (v : CPU) : (byteBackEdge.step v).reg 11#5 = v.reg 11#5 :=
    execute_keeps_register [byteBackEdge] v 11#5 rfl
  exact (kept before).trans (absorbByte_effect s).2.1

set_option maxRecDepth 8192 in
private theorem byteRun_data (s : CPU) (n : Nat) : dataEvents (byteIterations n) s = inputReadEvents (s.reg 11#5) n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [byteIterations, dataEvents_append, oneByte_data, ih, oneByte_cursor, inputReadEvents]; rfl

private theorem inputRead_bounds (src : Addr) (n : Nat) (a : Access) (h : a ∈ inputReadEvents src n) :
    ∃ j < n, a = .read (src + BitVec.ofNat 64 j) .byte := by
  induction n generalizing src with
  | zero => cases h
  | succ n ih =>
    rw [inputReadEvents, List.mem_cons] at h
    rcases h with rfl | later
    · exact ⟨0, by omega, by simp⟩
    · obtain ⟨j, bound, eq⟩ := ih _ later
      refine ⟨j + 1, by omega, ?_⟩
      rw [eq, BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 j)]

private theorem byteIterations_keepsTarget (s : CPU) (n : Nat) :
    (execute (byteIterations n) s).reg 25#5 = s.reg 25#5 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [byteIterations, execute_append, ih]
    exact execute_keeps_register byteIteration s 25#5 rfl

set_option maxRecDepth 8192 in
private theorem inputWord_data (s : CPU) :
    dataEvents inputWordOps s = inputReadEvents (s.reg 11#5) 8 ++ [.write (s.reg 25#5) .double] := by
  let head := execute inputWordHeader s
  let bytes := execute (byteIterations 8) head
  have headSource : head.reg 11#5 = s.reg 11#5 := by rw [show head = _ from inputWordHeader_effect s]; simp (config := {decide := true})
  have headDst : head.reg 25#5 = s.reg 25#5 := by rw [show head = _ from inputWordHeader_effect s]; simp (config := {decide := true})
  have tailData (u : CPU) : dataEvents inputWordTail u = [.write (u.reg 25#5) .double] := by
    simp [inputWordTail, dataEvents_append, inputWordWrite, countdownCode, dataEvents,
      Crypto.SHA512Block.RISCV64.scalar, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses]
  rw [inputWordOps, dataEvents_append, show dataEvents inputWordHeader s = [] from rfl, List.nil_append]
  change dataEvents (byteIterations 8 ++ inputWordTail) head = _
  rw [dataEvents_append, byteRun_data, headSource, tailData, show bytes.reg 25#5 = _ from byteIterations_keepsTarget head 8,
    headDst]

theorem inputBlock_exec (s : CPU) (n : Nat) : execute (inputBlockOps n) s = loadWords s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [inputBlockOps, execute_append, ih, execute_input_word, loadWords]

set_option maxRecDepth 8192 in
theorem shaParser_dataBounds (s : CPU) (layout : InitialScheduleLayout s) (count : s.reg 28#5 = 16#64)
    (n : Nat) (fit : n ≤ 16) (a : Access) (present : a ∈ dataEvents (inputBlockOps n) s) :
    (∃ j < 8 * n, a = .read (s.reg 11#5 + BitVec.ofNat 64 j) .byte) ∨
      (∃ j < n, a = .write (s.reg 25#5 + wordOffset j) .double) := by
  induction n with
  | zero => cases present
  | succ n ih =>
    rw [inputBlockOps, dataEvents_append, List.mem_append] at present
    rcases present with early | late
    · rcases ih (by omega) early with rd | wr
      · obtain ⟨j, fit, eq⟩ := rd
        exact .inl ⟨j, by omega, eq⟩
      · obtain ⟨j, fit, eq⟩ := wr
        exact .inr ⟨j, by omega, eq⟩
    · rw [inputBlock_exec, inputWord_data, List.mem_append] at late
      have step := loadWords_effect s layout count n (by omega)
      rcases late with read | write
      · obtain ⟨j, fit, eq⟩ := inputRead_bounds _ _ _ read
        refine .inl ⟨8 * n + j, by omega, ?_⟩
        rw [eq, step.source, wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
      · rw [List.mem_singleton, step.target] at write
        exact .inr ⟨n, by omega, write⟩

end Crypto.Ed25519.PublicKey.RISCV64
