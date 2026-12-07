import Proofs.BlsPsi.RISCVFragments

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access reg_put reg_advance pc_put pc_advance memory_put memory_advance)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations DataGrants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded fragment_replay checkFragment)
open Crypto.Keccak256 (byteLength)

inductive Child where
  | affine | negX | mulX | negY | mulY

def Child.site : Child → Nat
  | .affine => 68
  | .negX => 110
  | .mulX => 120
  | .negY => 156
  | .mulY => 168

def Child.delta : Child → Int
  | .affine => riscvAffineDelta
  | .mulX | .mulY => riscvMulDelta
  | .negX | .negY => riscvNegDelta

def Child.base (c : Child) (base : Addr) : Addr := base + BitVec.ofInt 64 c.delta

def Child.call (c : Child) : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (c.delta - Int.ofNat c.site)))))

set_option maxRecDepth 14000 in
theorem child_decodes (c : Child) : checkFragment riscvInstructions c.site [c.call] = true := by
  cases c <;> decide +kernel

private theorem call_delta (c : Child) (base : Addr) :
    base+BitVec.ofNat 64 c.site+BitVec.ofInt 64 (c.delta-Int.ofNat c.site) = c.base base := by
  cases c <;> rw [BitVec.add_assoc] <;> rfl

structure ChildEntry (c : Child) (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = c.base base
  ret : t.reg 1 = base+BitVec.ofNat 64 (c.site+4)
  mem : t.mem = s.mem
  reg : ∀ r : Reg, r ≠ 1 → t.reg r = s.reg r

theorem child_entry {base : Addr} {s : CPU} (c : Child)
    (pc : s.pc = base+BitVec.ofNat 64 c.site) : ChildEntry c base s (c.call.step s) := by
  have effect : c.call.step s =
    {(s.put 1#5 (s.pc+4#64)) with pc := s.pc+BitVec.ofInt 64 (c.delta-Int.ofNat c.site)} := rfl
  rw [effect]
  refine ⟨?_,?_,rfl,?_⟩
  · change s.pc+BitVec.ofInt 64 (c.delta-Int.ofNat c.site) = _
    rw [pc]
    exact call_delta c base
  · change (s.put 1#5 (s.pc+4#64)).reg 1#5 = _
    simp (config := {decide := true}) only [reg_put,if_neg,if_pos,pc,BitVec.ofNat_add,BitVec.add_assoc]
  · intro r h
    change (s.put 1#5 (s.pc+4#64)).reg r = _
    by_cases zero : r = 0
    · subst r; simp only [Crypto.RISCV64.reg_zero]
    · change r ≠ 1#5 at h
      rw [reg_put,if_neg zero,if_neg h]

end Crypto.BlsPsi.RISCV64
