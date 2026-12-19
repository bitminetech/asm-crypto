import Proofs.Secp256k1Sign.RISCVKeyCopy

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Copy (iterate)
open Crypto.ARM64.Imported (cells_write8_outside read8_write8)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

def keyState := iterate (runOps keyCode)
def keyEvents := Copy.trace (runOps keyCode) (observations keyCode)

def keyDest (s : CPU) := s.reg 2 + 121#64

structure KeyPrefix (s t : CPU) (n : Nat) : Prop where
  cursor : t.reg 6 = BitVec.ofNat 64 n
  pc : t.pc = s.pc + if n < 32 then 0#64 else 26#64
  stack : t.reg 2 = s.reg 2
  saved : ∀ r : Reg, 9#5 ≤ r → r ≤ 27#5 → t.reg r = s.reg r
  byte : ∀ i : Nat, i < n → t.mem.read8 (keyDest s + BitVec.ofNat 64 i) =
    s.mem.read8 (s.reg 9 + BitVec.ofNat 64 i)
  outside : ∀ a : Addr, n ≤ (a - keyDest s).toNat → t.mem.cells a = s.mem.cells a
  perm : t.mem.perm = s.mem.perm

attribute [local irreducible] runOps

theorem key_prefix (s : CPU) (cursor : s.reg 6 = 0) (apart : Separate32 (s.reg 9) (keyDest s))
    (n : Nat) (bound : n ≤ 32) : KeyPrefix s (keyState s n) n := by
  induction n with
  | zero =>
    rw [keyState,iterate]
    exact ⟨cursor,by simp,rfl,fun _ _ _ => rfl,by intro i h;omega,fun _ _ => rfl,rfl⟩
  | succ n ih =>
    have hn : n < 32 := by omega
    let u := keyState s n
    have prev : KeyPrefix s u n := ih (by omega)
    have pc : u.pc = s.pc := by rw [prev.pc,if_pos hn,BitVec.add_zero]
    have eq : keyState s (n+1) = runOps keyCode u := rfl
    have e := key_step u n hn prev.cursor
    have old : u.mem.read8 (s.reg 9 + BitVec.ofNat 64 n) =
        s.mem.read8 (s.reg 9 + BitVec.ofNat 64 n) := by
      unfold Arm64.Memory.read8
      rw [prev.outside _ (Nat.le_trans hn.le (apart ⟨n,hn⟩))]
    have updated := e.memory
    rw [prev.stack,prev.saved 9 (by decide) (by decide),old,← keyDest] at updated
    rw [eq]
    refine ⟨e.cursor,by rw [e.pc,pc],e.stack.trans prev.stack,
      fun j lo hi => (e.saved j lo hi).trans (prev.saved j lo hi),?_,?_,?_⟩
    · intro i hi
      rw [updated]
      by_cases last : i = n
      · subst i
        simp [read8_write8]
      · rw [← prev.byte i (by omega)]
        unfold Arm64.Memory.read8
        rw [cells_write8_outside _ _ _ _ (by bv_omega)]
    · intro a ha
      rw [updated,cells_write8_outside _ _ _ _ (by bv_omega),prev.outside _ (by omega)]
    · rw [updated,← prev.perm]
      funext j
      simp

theorem key_copy_effect (s : CPU) (cursor : s.reg 6 = 0) (apart : Separate32 (s.reg 9) (keyDest s)) :
    Relocated s.mem (keyState s 32).mem (s.reg 9) (keyDest s) := by
  have h := key_prefix s cursor apart 32 (by decide)
  exact ⟨fun i => h.byte _ i.isLt,h.outside,h.perm⟩

theorem key_copy_public {s t : CPU} (a : s.reg 6 = 0) (b : t.reg 6 = 0)
    (apartS : Separate32 (s.reg 9) (keyDest s)) (apartT : Separate32 (t.reg 9) (keyDest t))
    (pc : s.pc = t.pc) (key : s.reg 9 = t.reg 9) (stack : s.reg 2 = t.reg 2) :
    keyEvents s 32 = keyEvents t 32 := by
  suffices ∀ n ≤ 32, keyEvents s n = keyEvents t n from this _ (by decide)
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ i ih =>
    intro bound
    have hi : i < 32 := by omega
    have prev := ih (by omega)
    unfold keyEvents at *
    rw [Copy.trace,Copy.trace,prev]
    apply congrArg
    have x := key_prefix s a apartS i (by omega)
    have y := key_prefix t b apartT i (by omega)
    have atPC : (keyState s i).pc = (keyState t i).pc := by rw [x.pc,y.pc,pc]
    have sp := x.stack.trans (stack.trans y.stack.symm)
    have src := (x.saved 9 (by decide) (by decide)).trans
      (key.trans (y.saved 9 (by decide) (by decide)).symm)
    exact key_step_public atPC src sp (x.cursor.trans y.cursor.symm)

end Crypto.Secp256k1.Sign.RISCV64
