import Proofs.Secp256k1Sign.ARMCopy

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Copy (dest source offset word written iterate)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

def copyState := iterate (runDecoded copyCode)
def copyEvents := Copy.trace (runDecoded copyCode) (decodedEvents copyCode)

structure CopyReady (s : State) (b : Bool) : Prop where
  cursor : s.readReg64 .x15 = offset 8
  flag : s.readReg64 .x22 = bit64 b
  src : s.readReg64 .x13 = s.sp + 712#64
  dst : s.readReg64 .x14 = s.sp + 128#64
  grants : ∀ i < 8, CanCopy s.mem s.sp i

structure CopyView (s t : State) (b : Bool) (n : Nat) : Prop where
  memory : t.mem = written (s.mem) (s.sp) b false n
  cursor : t.readReg64 .x15 = offset (8-n)
  pc : t.pc = s.pc + if n < 8 then 0#64 else 28#64
  stack : t.sp = s.sp
  flag : t.readReg64 .x22 = bit64 b
  live : t.status = s.status
  src : t.readReg64 .x13 = s.sp + 712#64
  dst : t.readReg64 .x14 = s.sp + 128#64
  saved : ∀ j : BitVec 5, 18#5 ≤ j → j < 31#5 → t.readReg64 (.gpr j) = s.readReg64 (.gpr j)

theorem CopyView.allowed {s t : State} {b n} (v : CopyView s t b n) (c : CopyReady s b)
    (i : Nat) (hi : i < 8) : CanCopy t.mem t.sp i := by
  rw [v.memory,v.stack]
  obtain ⟨a,d,w⟩ := c.grants i hi
  exact ⟨Copy.readable _ _ _ _ _ _ a, Copy.readable _ _ _ _ _ _ d,
    (Copy.writable _ _ _ _ _ _).trans w⟩

attribute [local irreducible] runDecoded

theorem copy_prefix (s : State) (b : Bool) (h : CopyReady s b) (n : Nat) (bound : n ≤ 8) :
    CopyView s (copyState s n) b n := by
  induction n with
  | zero =>
    rw [copyState,iterate]
    exact ⟨rfl,h.cursor,by simp,rfl,h.flag,rfl,h.src,h.dst,fun _ _ _ => rfl⟩
  | succ n ih =>
    have hn : n < 8 := by omega
    let u := copyState s n
    have prev : CopyView s u b n := ih (by omega)
    have pc : u.pc = s.pc := by rw [prev.pc,if_pos hn,BitVec.add_zero]
    have eq : copyState s (n+1) = runDecoded copyCode u := by rw [copyState,iterate]; rfl
    have cursor : u.readReg64 .x15 = offset (7-n+1) := by
      rw [prev.cursor,show 8-n = 7-n+1 by omega]
    have e := copy_step u (7-n) (by omega) b cursor prev.flag
      (by rw [prev.src,prev.stack]) (by rw [prev.dst,prev.stack]) (prev.allowed h _ (by omega))
    rw [eq]
    refine ⟨?_,?_,?_,e.stack.trans prev.stack,?_,e.live.trans prev.live,e.src.trans prev.src,e.dst.trans prev.dst,?_⟩
    · rw [e.memory,prev.stack,prev.memory,Copy.next _ _ _ _ n hn]
      rfl
    · rw [e.cursor,show 8-(n+1) = 7-n by omega]
    · rw [e.pc,pc]
      split <;> split <;> first | rfl | omega
    · exact (e.saved 22#5 (by decide) (by decide)).trans prev.flag
    · intro j lo hi
      exact (e.saved j lo hi).trans (prev.saved j lo hi)

theorem copy_complete (s : State) (b : Bool) (h : CopyReady s b) (i : Nat) (hi : i < 8) :
    ((copyState s 8).mem).read64 (dest (s.sp) i) =
      selectWord b ((s.mem).read64 (dest (s.sp) i))
        ((s.mem).read64 (source (s.sp) i)) := by
  rw [(copy_prefix s b h 8 (by decide)).memory,Copy.complete _ _ _ _ i hi]

theorem copy_public {s t : State} {b c : Bool} (hs : CopyReady s b) (ht : CopyReady t c)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) : copyEvents s 8 = copyEvents t 8 := by
  apply Copy.trace_eq
  intro i hi
  have x := copy_prefix s b hs i (by omega)
  have y := copy_prefix t c ht i (by omega)
  have atPC : (copyState s i).pc = (copyState t i).pc := by rw [x.pc,y.pc,pc]
  have sp := x.stack.trans (stack.trans y.stack.symm)
  have dec : 8 - i = 7 - i + 1 := by omega
  exact copy_step_public (s := copyState s i) (t := copyState t i) (7 - i) atPC sp (by rw [x.cursor,dec]) (by rw [y.cursor,dec])
    (by rw [x.src,x.stack]) (by rw [y.src,y.stack]) (by rw [x.dst,x.stack]) (by rw [y.dst,y.stack])
    (x.allowed hs _ (by omega)) (y.allowed ht _ (by omega))

end Crypto.Secp256k1.Sign.ARM64
