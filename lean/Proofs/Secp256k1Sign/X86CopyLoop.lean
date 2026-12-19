import Proofs.Secp256k1Sign.X86Copy

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.X86_64 (byteView)
open ECDH.X86_64 (parentTrace)
open Copy (dest source offset word written iterate)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

def copyState := iterate (runOps copyCode)
def copyEvents := Copy.trace (runOps copyCode) (parentTrace copyCode)

structure CopyReady (s : Cpu) (b : Bool) : Prop where
  cursor : s.regs.get .rcx = offset 0
  flag : s.regs.get .rbp = bit64 b
  live : s.ms = none
  target : canonical s.rip = true

structure CopyView (s t : Cpu) (b : Bool) (n : Nat) : Prop where
  memory : byteView t.mem = written (byteView s.mem) (s.regs.get .rsp) b true n
  cursor : t.regs.get .rcx = offset n
  pc : t.rip = s.rip + if n < 8 then 0#64 else 38#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  flag : t.regs.get .rbp = bit64 b
  live : t.ms = none
  saved : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rcx → t.regs.get r = s.regs.get r

attribute [local irreducible] runOps

theorem copy_prefix (s : Cpu) (b : Bool) (h : CopyReady s b) (n : Nat) (bound : n ≤ 8) :
    CopyView s (copyState s n) b n := by
  induction n with
  | zero =>
    rw [copyState,iterate]
    exact ⟨rfl,h.cursor,by simp,rfl,h.flag,h.live,fun _ _ _ _ => rfl⟩
  | succ n ih =>
    have hn : n < 8 := by omega
    let u := copyState s n
    have prev : CopyView s u b n := ih (by omega)
    have pc : u.rip = s.rip := by rw [prev.pc,if_pos hn,BitVec.add_zero]
    have eq : copyState s (n+1) = runOps copyCode u := by rw [copyState,iterate]; rfl
    have e := copy_step u n hn b prev.live prev.cursor prev.flag (pc.symm ▸ h.target)
    rw [eq]
    refine ⟨?_,e.cursor,?_,?_,?_,e.live,?_⟩
    · rw [e.memory,prev.stack,prev.memory,Copy.next _ _ _ _ n hn]
      rfl
    · rw [e.pc,pc]
    · exact (e.saved _ (by decide) (by decide) (by decide)).trans prev.stack
    · exact (e.saved _ (by decide) (by decide) (by decide)).trans prev.flag
    · intro r j k l
      exact (e.saved r j k l).trans (prev.saved r j k l)

theorem copy_complete (s : Cpu) (b : Bool) (h : CopyReady s b) (i : Nat) (hi : i < 8) :
    (byteView (copyState s 8).mem).read64 (dest (s.regs.get .rsp) i) =
      selectWord b ((byteView s.mem).read64 (dest (s.regs.get .rsp) i))
        ((byteView s.mem).read64 (source (s.regs.get .rsp) i)) := by
  rw [(copy_prefix s b h 8 (by decide)).memory,Copy.complete _ _ _ _ i hi]

theorem copy_public {s t : Cpu} {b c : Bool} (hs : CopyReady s b) (ht : CopyReady t c)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) : copyEvents s 8 = copyEvents t 8 := by
  apply Copy.trace_eq
  intro i hi
  have x := copy_prefix s b hs i (by omega)
  have y := copy_prefix t c ht i (by omega)
  have atPC : (copyState s i).rip = (copyState t i).rip := by rw [x.pc,y.pc,pc]
  have sp := x.stack.trans (stack.trans y.stack.symm)
  exact copy_step_public atPC sp (x.cursor.trans y.cursor.symm) x.live y.live

end Crypto.Secp256k1.Sign.X86_64
