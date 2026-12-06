import Proofs.BlsG2Add.RISCVSelectStep
import Proofs.BlsG1Double.SelectMemory

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4100000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.BlsG2Double.RISCV64 (loop)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsG1Double (later_read)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)

def readRegisters : List Reg := [24,29,28,9,18]

structure SelectReady (s : CPU) : Prop where
  extent : (pointRegion (s.reg 19#5)).Valid
  sources : ∀ r ∈ readRegisters, (pointRegion (s.reg r)).Valid
  aliases : ∀ r ∈ readRegisters, s.reg 19#5 = s.reg r ∨ (pointRegion (s.reg 19#5)).Disjoint (pointRegion (s.reg r))
  count : s.reg 30#5 = 36#64

def finalMemory (s : CPU) (n : Nat) :=
  writeWords s.mem (s.reg 19#5) (fun i => selectedAt s (BitVec.ofNat 64 (8 * i))) n

structure SelectPrefix (s out : CPU) (n : Nat) : Prop where
  memory : out.mem = finalMemory s n
  cursors : ∀ r ∈ cursorRegisters, out.reg r = s.reg r + BitVec.ofNat 64 (8 * n)
  masks : ∀ r ∈ maskRegisters, out.reg r = s.reg r
  count : out.reg 30#5 = s.reg 30#5 - BitVec.ofNat 64 n
  pc : out.pc = if n = 36 then s.pc+64#64 else s.pc

private theorem keep_read {s out : CPU} {n : Nat}
    (ready : SelectReady s) (done : SelectPrefix s out n) (fits : n < 36)
    (r : Reg) (held : r ∈ readRegisters) :
    out.mem.read64 (out.reg r + 0#64) = s.mem.read64 (s.reg r + BitVec.ofNat 64 (8 * n)) := by
  have ptr : r ∈ cursorRegisters := by
    simp only [readRegisters,List.mem_cons,List.not_mem_nil,or_false] at held
    rcases held with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [BitVec.add_zero,done.cursors r ptr,done.memory]
  exact later_read _ _ _ _ _ n 36 ready.extent (ready.sources r held) (ready.aliases r held) (by omega) fits

private theorem keep_selection {s out : CPU} {n : Nat} (ready : SelectReady s)
    (done : SelectPrefix s out n) (fits : n < 36) :
    selectedAt out 0 = selectedAt s (BitVec.ofNat 64 (8 * n)) := by
  unfold selectedAt
  dsimp only
  simp only [show (0 : Addr) = 0#64 from rfl]
  rw [keep_read ready done fits 24#5 (by decide),keep_read ready done fits 29#5 (by decide),
    keep_read ready done fits 28#5 (by decide),keep_read ready done fits 9#5 (by decide),
    keep_read ready done fits 18#5 (by decide),done.masks 10#5 (by decide),done.masks 11#5 (by decide),
    done.masks 14#5 (by decide),done.masks 15#5 (by decide)]

theorem select_loop (s : CPU) (ready : SelectReady s) (n : Nat) (fits : n ≤ 36) :
    SelectPrefix s (loop selectCycle n s) n := by
  induction n with
  | zero => exact ⟨rfl,fun _ _ => by simp [loop],fun _ _ => rfl,by simp [loop],rfl⟩
  | succ n ih =>
    let t := loop selectCycle n s
    have before := ih (by omega)
    have now := select_cycle_effect t
    have loc : t.pc = s.pc := by simpa only [if_neg (by omega : n ≠ 36)] using before.pc
    have done : t.reg 30#5 = 1#64 ↔ n+1 = 36 := by
      rw [before.count,ready.count,← BitVec.toNat_inj,BitVec.toNat_sub,BitVec.toNat_ofNat]
      have repr : 2^64 - n % 2^64 + 36 = (36-n)+2^64 := by
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      change (2^64 - n % 2^64 + 36) % 2^64 = 1 ↔ _
      rw [repr,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      omega
    change SelectPrefix s (execute selectCycle t) (n+1)
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [now.memory,before.memory,before.cursors 19#5 (by decide),keep_selection ready before (by omega)]
      rfl
    · intro r h
      rw [now.pointers r h,before.cursors r h,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · intro r h
      exact (now.preserved r h).trans (before.masks r h)
    · rw [now.count,before.count,BitVec.sub_sub,BitVec.ofNat_add]
    · rw [now.pc,loc]
      by_cases last : n+1 = 36
      · rw [if_pos (done.mpr last),if_pos last]
      · rw [if_neg (fun h => last (done.mp h)),if_neg last]

theorem select_words (s : CPU) (ready : SelectReady s) (i : Fin 36) :
    wordAt (loop selectCycle 36 s).mem (s.reg 19#5) i.val = selectedAt s (BitVec.ofNat 64 (8 * i.val)) := by
  rw [(select_loop s ready 36 (by decide)).memory]
  exact writeWords_word _ _ _ 36 _ i.isLt (by decide)

end Crypto.BlsG2Add.RISCV64
