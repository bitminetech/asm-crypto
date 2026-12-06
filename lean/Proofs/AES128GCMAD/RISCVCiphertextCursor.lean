import Proofs.AES128GCMAD.RISCVHashEntry
import Proofs.AES128GCMAD.RISCVFirstMaterial

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR.RISCV64 (Op observations runDecoded DataGrants region_access_read)
open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapper_pc_plus wrapperStack)

def cursorArgs : List Op := [scalar (.load .double 23 19 8) 4, scalar (.add 23 23 19) 2]

set_option maxRecDepth 10000 in
private theorem cursor_code : checkFragment 0xd2 cursorArgs = true := by decide +kernel

private theorem cursor_effect (s : CPU) :
    runDecoded cursorArgs s = (s.advance 6).put 23#5 (s.reg 19#5 + s.mem.read64 (s.reg 19#5 + 8#64)) := by
  let loaded := (s.advance 4).put 23#5 (s.mem.read64 (s.reg 19#5 + 8#64))
  change (loaded.advance 2).put 23#5 (loaded.reg 23#5 + loaded.reg 19#5) = _
  have addr : loaded.reg 19#5 = s.reg 19#5 := by
    unfold loaded
    rw [Crypto.RISCV64.reg_put, if_neg (by decide), if_neg (by decide), Crypto.RISCV64.reg_advance]
  have offset : loaded.reg 23#5 = s.mem.read64 (s.reg 19#5 + 8#64) := by
    unfold loaded
    rw [Crypto.RISCV64.reg_put, if_neg (by decide), if_pos rfl]
  rw [addr, offset, BitVec.add_comm]
  simp [loaded, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, BitVec.add_assoc]

set_option maxRecDepth 10500 in
theorem capture_cursor {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (material : FirstMaterial call s) :
    let next := runDecoded cursorArgs s
    Serial base s (observations cursorArgs s) next ∧ next.pc = wrapperPC base 0xd8 ∧
    next.reg 23#5 = (ciphertextPayload call).base ∧ next.reg 2#5 = wrapperStack call.cpu ∧
    WorkRegisters call next ∧ next.mem = s.mem := by
  have allowed : (Access.read (s.reg 19#5 + 8#64) .double).permitted s.mem = true := by
    rw [material.work.arguments.sealed]
    exact region_access_read _ _ call.inputAccess.valid (fun p hit => path.keeps_read p (call.inputAccess.bytes p hit))
      8 .double (by change 16 ≤ call.inputExtent; have := input_header call; omega) call.inputAligned (by decide)
  have data : DataGrants cursorArgs s := by
    refine ⟨?_, rfl, trivial⟩
    change ((Access.read (s.reg 19#5 + 8#64) .double).permitted s.mem && true) = true
    simpa only [Bool.and_true] using allowed
  refine ⟨wrapper_segment call path cursor_code material.pc data, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cursor_effect, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, material.pc, wrapper_pc_plus]
  · rw [cursor_effect]
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, if_false, if_true, material.work.arguments.sealed]
    have encoded := (input_encoding_kept call path).offset
    change s.mem.read64 (call.cpu.reg 12#5 + 8#64) = BitVec.ofNat 64 call.sealed.offset at encoded
    rw [encoded]
    rfl
  · rw [cursor_effect]
    simpa (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, if_false] using material.stack
  · constructor
    · apply material.work.arguments.kept
      intro r known
      simp only [List.mem_cons, List.not_mem_nil, or_false] at known
      rw [cursor_effect]
      rcases known with rfl | rfl | rfl | rfl | rfl <;>
        simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, if_false]
    · rw [cursor_effect]
      simpa (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, if_false] using material.work.count
  · rw [cursor_effect]
    rfl

end Crypto.AES128GCMAD.RISCV64
