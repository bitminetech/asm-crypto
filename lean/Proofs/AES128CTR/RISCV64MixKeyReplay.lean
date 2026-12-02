import Proofs.AES128CTR.RISCV64MixKey
import Proofs.AES128CTR.RISCV64OperandGrants
import Proofs.AES128CTR.RISCV64PublicFragment

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (PublicFlow)

def keyLoopRoutine (first : Bool) : CtrRoutine := if first then .encrypt else .mix
def keyLoopOffset (first : Bool) : Nat := if first then Crypto.Keccak256.byteLength (encrypt4Instructions.take 20) else 0x208
def keyLoopPC (base : BitVec 64) (first : Bool) : BitVec 64 :=
  (keyLoopRoutine first).address base + BitVec.ofNat 64 (keyLoopOffset first)

set_option maxRecDepth 8192 in
theorem key_loop_fragment_checked (first : Bool) :
    checkFragment (keyLoopRoutine first) (keyLoopOffset first) (mixKeyBody first ++ mixKeyLatch first) = true := by
  cases first <;> decide +kernel

private theorem key_cycle_data (s : CPU) (first : Bool)
    (read : (Access.read (mixKeyDataAddress s first) .double).permitted s.mem = true)
    (key : (Access.read (mixKeySourceAddress s first) .double).permitted s.mem = true)
    (write : (Access.write (mixKeyDataAddress s first) .double).permitted s.mem = true) :
    DataGrants (mixKeyBody first ++ mixKeyLatch first) s := by
  rw [data_grants_append]
  refine ⟨?_, DataGrants.no_memory _ _ (by cases first <;> decide +kernel)⟩
  let data := mixKeyDataAddress s first
  let source := mixKeySourceAddress s first
  let addr := (s.advance 4).put 6#5 data
  let value := (addr.advance 4).put 7#5 (addr.mem.read64 (addr.reg 6#5 + 0#64))
  let keyAddr := (value.advance 4).put 28#5 (value.reg (keyLoopKeyRegister first) + value.reg 5#5)
  let readKey := (keyAddr.advance 4).put 29#5 (keyAddr.mem.read64 (keyAddr.reg 28#5 + 0#64))
  let result := (readKey.advance 4).put 7#5 (readKey.reg 7#5 ^^^ readKey.reg 29#5)
  have dataPtr : addr.reg 6#5 = data := by simp (config := {decide := true}) only [addr, Crypto.RISCV64.reg_put, if_pos, if_neg]
  have keyPtr : keyAddr.reg 28#5 = source := by
    cases first <;>
      simp (config := {decide := true}) only [keyAddr, value, addr, source, mixKeySourceAddress,
        keyLoopKeyRegister, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, if_true, if_false]
  have resultPtr : result.reg 6#5 = data := by
    simpa (config := {decide := true}) only [result, readKey, keyAddr, value, Crypto.RISCV64.reg_put,
      Crypto.RISCV64.reg_advance, if_false] using dataPtr
  change ([] : List Access).all (Access.permitted s.mem) = true ∧ ([Access.read (addr.reg 6#5 + 0#64) .double]).all (Access.permitted addr.mem) = true ∧ ([] : List Access).all (Access.permitted value.mem) = true ∧
    ([Access.read (keyAddr.reg 28#5 + 0#64) .double]).all (Access.permitted keyAddr.mem) = true ∧ ([] : List Access).all (Access.permitted readKey.mem) = true ∧
    ([Access.write (result.reg 6#5 + 0#64) .double]).all (Access.permitted result.mem) = true ∧ True
  refine ⟨rfl, ?_, rfl, ?_, rfl, ?_, True.intro⟩
  · simpa only [List.all_cons, List.all_nil, Bool.and_true, BitVec.add_zero, dataPtr] using read
  · simpa only [List.all_cons, List.all_nil, Bool.and_true, BitVec.add_zero, keyPtr] using key
  · simpa only [List.all_cons, List.all_nil, Bool.and_true, BitVec.add_zero, resultPtr] using write

structure KeyLoopPermissions (s : CPU) (first : Bool) : Prop where
  read : ∀ i : Fin 8, (Access.read (mixLaneAddress (s.reg (keyLoopDataRegister first)) i) .double).permitted s.mem = true
  key : ∀ i : Fin 8, (Access.read (mixLaneAddress (s.reg (keyLoopKeyRegister first)) i) .double).permitted s.mem = true
  write : ∀ i : Fin 8, (Access.write (mixLaneAddress (s.reg (keyLoopDataRegister first)) i) .double).permitted s.mem = true

attribute [local irreducible] runMixKeyCycle

def keyLoopEvents (s : CPU) (first : Bool) : Nat → List (List Access)
  | 0 => []
  | n + 1 => keyLoopEvents s first n ++ observations (mixKeyBody first ++ mixKeyLatch first) (runKeyLoop s first n)

set_option maxRecDepth 8192 in
theorem key_loop_observed (base : BitVec 64) (s : CPU) (first : Bool) (pc : s.pc = keyLoopPC base first)
    (initial : s.reg 5#5 = 0#64) (apart : MixKeySeparation s first)
    (access : KeyLoopPermissions s first) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s)
    (n : Nat) (bound : n ≤ 8) :
    CtrNativeRun base s (keyLoopEvents s first n) (runKeyLoop s first n) ∧ (keyLoopEvents s first n).length = 9 * n := by
  induction n with
  | zero => exact ⟨.nil s, rfl⟩
  | succ n ih =>
    let prior := runKeyLoop s first n
    let i : Fin 8 := ⟨n, by omega⟩
    obtain ⟨front, headSize⟩ := ih (by omega)
    have phase := key_loop_effect s first n (by omega) initial apart
    have cursor : prior.pc = keyLoopPC base first := by rw [phase.pc, pc, if_pos (by omega : n < 8), BitVec.add_zero]
    have data : mixKeyDataAddress prior first = mixLaneAddress (s.reg (keyLoopDataRegister first)) i := by
      rw [mixKeyDataAddress, phase.regs _ (by cases first <;> unfold mixKeyRegisters <;> decide), phase.index]
      rfl
    have key : mixKeySourceAddress prior first = mixLaneAddress (s.reg (keyLoopKeyRegister first)) i := by
      rw [mixKeySourceAddress, phase.regs _ (by cases first <;> unfold mixKeyRegisters <;> decide), phase.index]
      rfl
    have allowed := key_cycle_data prior first
      (by rw [data]; exact front.permitted_after _ (access.read i))
      (by rw [key]; exact front.permitted_after _ (access.key i))
      (by rw [data]; exact front.permitted_after _ (access.write i))
    have back := fragment_observed (key_loop_fragment_checked first) cursor
      (front.keeps_code code) (front.keeps_exec entry) allowed
    rw [run_append] at back
    have cycle : CtrNativeRun base prior (observations (mixKeyBody first ++ mixKeyLatch first) prior) (runMixKeyCycle prior first) := by
      simpa only [runMixKeyCycle] using back
    have nine : (mixKeyBody first ++ mixKeyLatch first).length = 9 := by cases first <;> rfl
    exact ⟨front.append cycle, by rw [keyLoopEvents, List.length_append, headSize, observations_length, nine, Nat.mul_succ]⟩

theorem key_loop_native (base : BitVec 64) (s : CPU) (first : Bool) (pc : s.pc = keyLoopPC base first)
    (initial : s.reg 5#5 = 0#64) (apart : MixKeySeparation s first)
    (access : KeyLoopPermissions s first) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s)
    (n : Nat) (bound : n ≤ 8) :
    ∃ events, CtrNativeRun base s events (runKeyLoop s first n) ∧ events.length = 9 * n :=
  ⟨_, key_loop_observed base s first pc initial apart access code entry n bound⟩

def keyLoopPublicRegisters (first : Bool) : List Crypto.RISCV64.Reg :=
  if first then [0#5, 2#5, 5#5, 9#5, 18#5] else [0#5, 1#5, 2#5, 5#5, 10#5, 11#5, 12#5]

theorem key_loop_public_trace {s t : CPU} (first : Bool) (n : Nat) (same : PublicFlow (keyLoopPublicRegisters first) s t) :
    keyLoopEvents s first n = keyLoopEvents t first n ∧
    PublicFlow (keyLoopPublicRegisters first) (runKeyLoop s first n) (runKeyLoop t first n) := by
  induction n with
  | zero => exact ⟨rfl, same⟩
  | succ n ih =>
    have tail := public_fragment (ops := mixKeyBody first ++ mixKeyLatch first)
      (selected := keyLoopPublicRegisters first) (by cases first <;> decide +kernel) ih.2
    refine ⟨congrArg₂ List.append ih.1 tail.1, ?_⟩
    simpa only [run_append, runMixKeyCycle, runKeyLoop] using tail.2

end Crypto.AES128CTR.RISCV64
