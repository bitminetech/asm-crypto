import Proofs.Ed25519PublicKey.RISCV64PowerInputCopy

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Op execute execute_keeps_register)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.X25519.Invert (exponentWord)

structure PowerExponentTable (s : CPU) : Prop where
  words : ∀ i : Fin 4, s.mem.read64 (s.reg 18#5 + BitVec.ofNat 64 (8 * i.val)) = exponentWord i.val
  result : ∀ i : Fin 4, ∀ j : Fin 8, 32 ≤
    (s.reg 18#5 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (s.reg 2#5 + 32#64)).toNat
  scratch : ∀ i : Fin 4, ∀ j : Fin 8, 64 ≤
    (s.reg 18#5 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (s.reg 2#5 - 64#64)).toNat

private theorem squaredReg (s : CPU) (g : PowerRoundGeometry s) (r : Crypto.RISCV64.Reg)
    (held : r = 9#5 ∨ r = 18#5) : (powerSquared s).reg r = s.reg r := by
  rcases held with rfl | rfl
  · exact ((field_result .mul _ g.squareEven).registers _ (by decide)).trans
      (execute_keeps_register squareCall _ _ (by decide +kernel))
  · exact ((field_result .mul _ g.squareEven).registers _ (by decide)).trans
      (execute_keeps_register squareCall _ _ (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem powerSquared_table (s : CPU) (n : Nat) (table : PowerExponentTable s)
    (prev : ∀ i < n, PowerRoundGeometry (powerLoop s i)) (g : PowerRoundGeometry (powerLoop s n)) (idx : Fin 4) :
    let t := powerSquared (powerLoop s n)
    t.mem.read64 (t.reg 18#5 + BitVec.ofNat 64 (8 * idx.val)) = exponentWord idx.val := by
  let m := powerLoop s n
  let t := powerSquared m
  have reg : t.reg 18#5 = s.reg 18#5 :=
    (squaredReg m g 18#5 (.inr rfl)).trans (powerLoop_keeps s n 18#5 (.inr rfl) prev)
  have sp : m.reg 2#5 = s.reg 2#5 := powerLoop_stack s n prev
  change t.mem.read64 (t.reg 18#5 + BitVec.ofNat 64 (8 * idx.val)) = _
  rw [reg, ← table.words idx]
  apply read64_eq_of_cells
  intro j
  let p := s.reg 18#5 + BitVec.ofNat 64 (8 * idx.val) + BitVec.ofNat 64 j.val
  have inner : t.mem.cells p = m.mem.cells p :=
    powerField_outside m (powerSquareEntry m) true (squareArgs m) g.squareEven p
      (by rw [sp]; exact table.result idx j) (by rw [sp]; exact table.scratch idx j)
  exact inner.trans (powerLoop_outside s n p prev (table.result idx j) (table.scratch idx j))

set_option maxRecDepth 8192 in
def powerReference_fromLinkedTable (s : CPU) (pcEven : s.pc.toNat % 2 = 0)
    (geom : PowerInputCopyGeometry s) (table : PowerExponentTable (powerEntered s)) :
    PowerReferenceInput (powerEntered s) (fieldAt s (s.reg 11#5)) := by
  let start := powerEntered s
  let rounds := powerEntered_roundGeometry s pcEven
  have entered := powerEntered_control s
  have even : start.pc.toNat % 2 = 0 := by rw [entered.1]; exact evenPlus _ _ pcEven (by decide)
  refine ⟨powerEntered_identity s, rounds, ?_, ?_, ?_⟩
  · intro n bound
    exact (squaredReg (powerLoop start n) (rounds n bound) 9#5 (.inl rfl)).trans
      (powerLoop_control start even entered.2 n bound).2
  · intro n bound
    let i : Fin 4 := ⟨(254 - n) / 64, by omega⟩
    exact powerSquared_table start n table (fun j hj => rounds j (by omega)) (rounds n bound) i
  · intro n bound
    exact (powerProbe_baseRead _ (rounds n bound)).trans
      ((powerLoop_baseRead start n (fun i h => rounds i (by omega))).trans (powerEntered_base s geom))

end Crypto.Ed25519.PublicKey.RISCV64
