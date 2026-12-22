import Proofs.Secp256k1Sign.RISCVCopy

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Reg)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Copy (dest source offset word written iterate)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

def copyState := iterate (runOps copyCode)
def copyEvents := Copy.trace (runOps copyCode) (observations copyCode)

structure CopyReady (s : CPU) (b : Bool) : Prop where
  cursor : s.reg 6 = offset 8
  flag : s.reg 5 = 0#64 - bit64 b


structure CopyView (s t : CPU) (b : Bool) (n : Nat) : Prop where
  memory : t.mem = written (s.mem) (s.reg 2) b false n
  cursor : t.reg 6 = offset (8-n)
  pc : t.pc = s.pc + if n < 8 then 0#64 else 30#64
  stack : t.reg 2 = s.reg 2
  flag : t.reg 5 = 0#64 - bit64 b
  saved : ∀ r : Reg, 18#5 ≤ r → r ≤ 27#5 → t.reg r = s.reg r

attribute [local irreducible] runOps

theorem copy_prefix (s : CPU) (b : Bool) (h : CopyReady s b) (n : Nat) (bound : n ≤ 8) :
    CopyView s (copyState s n) b n := by
  induction n with
  | zero =>
    rw [copyState,iterate]
    exact ⟨rfl,h.cursor,by simp,rfl,h.flag,fun _ _ _ => rfl⟩
  | succ n ih =>
    have hn : n < 8 := by omega
    let u := copyState s n
    have prev : CopyView s u b n := ih (by omega)
    have pc : u.pc = s.pc := by rw [prev.pc,if_pos hn,BitVec.add_zero]
    have eq : copyState s (n+1) = runOps copyCode u := by rw [copyState,iterate]; rfl
    have cursor : u.reg 6 = offset (7-n+1) := by
      rw [prev.cursor,show 8-n = 7-n+1 by omega]
    have e := copy_step u (7-n) (by omega) b cursor prev.flag
    rw [eq]
    refine ⟨?_,?_,?_,e.stack.trans prev.stack,?_,?_⟩
    · rw [e.memory,prev.stack,prev.memory,Copy.next _ _ _ _ n hn]
      rfl
    · rw [e.cursor,show 8-(n+1) = 7-n by omega]
    · rw [e.pc,pc]
      split <;> split <;> first | rfl | omega
    · exact e.mask.trans prev.flag
    · intro j lo hi
      exact (e.saved j lo hi).trans (prev.saved j lo hi)

theorem copy_complete (s : CPU) (b : Bool) (h : CopyReady s b) (i : Nat) (hi : i < 8) :
    ((copyState s 8).mem).read64 (dest (s.reg 2) i) =
      selectWord b ((s.mem).read64 (dest (s.reg 2) i))
        ((s.mem).read64 (source (s.reg 2) i)) := by
  rw [(copy_prefix s b h 8 (by decide)).memory,Copy.complete _ _ _ _ i hi]

theorem copy_public {s t : CPU} {b c : Bool} (hs : CopyReady s b) (ht : CopyReady t c)
    (pc : s.pc = t.pc) (stack : s.reg 2 = t.reg 2) : copyEvents s 8 = copyEvents t 8 := by
  apply Copy.trace_eq
  intro i hi
  have x := copy_prefix s b hs i (by omega)
  have y := copy_prefix t c ht i (by omega)
  have atPC : (copyState s i).pc = (copyState t i).pc := by rw [x.pc,y.pc,pc]
  have sp := x.stack.trans (stack.trans y.stack.symm)
  exact copy_step_public atPC sp (x.cursor.trans y.cursor.symm)

end Crypto.Secp256k1.Sign.RISCV64
