import Proofs.BlsPairingCheck.ARMArguments
import Proofs.BlsPairingCheck.ARMCall

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop.ARM64 (Carried)

structure Preserved (s t : Arm64.State) : Prop where
  stack : t.sp = s.sp
  live : t.status = s.status
  x18 : t.readReg64 .x18 = s.readReg64 .x18
  vectors : t.vregs = s.vregs
  fpsr : t.fpsr = s.fpsr
  thread : t.tpidrEl0 = s.tpidrEl0

variable {s t : Arm64.State} {l : Layout} {i n k : Nat} {len : Word}

theorem Preserved.refl (s : Arm64.State) : Preserved s s := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Preserved.trans {u : Arm64.State} (h : Preserved s t) (g : Preserved t u) : Preserved s u :=
  ⟨g.stack.trans h.stack,
   g.live.trans h.live,
   g.x18.trans h.x18,
   g.vectors.trans h.vectors,
   g.fpsr.trans h.fpsr,
   g.thread.trans h.thread⟩

private theorem scale (k : Nat) (hk : k < 4) :
    BitVec.ofNat 64 k * 576#64 = BitVec.ofNat 64 (576 * k) := by
  have z : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases z with rfl|rfl|rfl|rfl <;> decide +kernel

theorem prepare_g2 (h : Pointers l i n k s) (room : k < 4) :
    let t := runDecoded g2Args s
    Preserved s t ∧ t.pc = s.pc + 20#64 ∧ t.mem = s.mem ∧
    Pointers l i n k t ∧ t.readReg64 .x25 = l.row k ∧ G2Args l i k t := by
  dsimp only
  obtain ⟨work,output,remaining,current,count⟩ := h
  simp (config := {decide := true}) [Arm64.State.readReg64,Arm64.RegFile.read] at work output remaining current count
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,⟨?_,?_,?_,?_,?_⟩,?_,⟨?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [g2Args,addImm,runDecoded,Arm64.execInstWithSvc,
    Arm64.execDataProc3,Arm64.execMoveWide,Arm64.evalAddSub,addWithCarry64_add,Arm64.State.readReg,
    Arm64.State.writeReg,Arm64.State.readReg64,Arm64.State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write,
    Arm64.State.advancePC,
    work,output,remaining,current,count,scale k room,Layout.row,Layout.queue,BlsMillerLoop.addr,BitVec.add_assoc]
  all_goals bv_omega

#print axioms Preserved.refl
#print axioms Preserved.trans
#print axioms prepare_g2

end Crypto.BlsPairingCheck.ARM64
