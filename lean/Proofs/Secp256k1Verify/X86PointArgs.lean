import Proofs.Secp256k1Verify.PointStage
import Proofs.Secp256k1Verify.X86Blocks
import Proofs.Secp256k1Verify.X86Args
import Proofs.Secp256k1PointAffine.X86Arguments

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes)
open Crypto.P256.PointLoad.X86_64 (addressArgument moveArgument)
open Crypto.Secp256k1.PointAffine.X86_64 (withArgument move_state address_state)

open Crypto.X86_64.Linked (LinkedReplay)

set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

def pointArgs : Stage → List Instr
  | .generator => [addressArgument .rdx .rsp 192 8,addressArgument .rsi .rsp 672 8,addressArgument .rdi .rsp 96 5]
  | .peer => [addressArgument .rdx .rsp 288 8,addressArgument .rsi .rsp 704 8,addressArgument .rdi .rsp 0 4]
  | .combine => [addressArgument .rdi .rsp 192 8,addressArgument .rsi .rsp 288 8,addressArgument .rdx .rsp 384 8]
  | .normalize => [addressArgument .rdi .rsp 384 8,addressArgument .rsi .rsp 480 8]

def pointOffset : Stage → Nat
  | .generator => 886
  | .peer => 912
  | .combine => 937
  | .normalize => 966

def pointFirst : Stage → Nat
  | .generator => 173
  | .peer => 177
  | .combine => 181
  | .normalize => 185

def pointWidth : Stage → BitVec 64
  | .generator => 21
  | .peer => 20
  | .combine => 24
  | .normalize => 16

theorem point_bytes : ∀ stage : Stage,
    span (pointFirst stage) (pointArgs stage).length = pointArgs stage ∧
    (pointOffset stage,pointFirst stage,(pointArgs stage).length) ∈ blocks := by
  intro stage
  cases stage <;> decide +kernel

structure PointPrepared (stage : Stage) (s t : Cpu) : Prop where
  first : t.regs.get .rdi = s.regs.get .rsp + stage.left
  second : t.regs.get .rsi = s.regs.get .rsp + stage.right
  product : stage ≠ .normalize → t.regs.get .rdx = s.regs.get .rsp + stage.dst
  pc : t.rip = s.rip + pointWidth stage
  memory : t.mem = s.mem
  live : t.ms = none
  saved : ∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → t.regs.get r = s.regs.get r

theorem point_effect_args (stage : Stage) (s : Cpu) (live : s.ms = none) :
    PointPrepared stage s (runOps (pointArgs stage) s) := by
  cases stage <;> constructor
  all_goals try
    intro r a b c d
    have h0 := Ne.symm a
    have h1 := Ne.symm b
    have h2 := Ne.symm c
    have h3 := Ne.symm d
  all_goals simp (config := {decide := true}) [Stage.left,Stage.right,Stage.dst,pointWidth,pointArgs,runOps,address_state,withArgument,
    Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc, *]

theorem point_args_public (stage : Stage) {s t : Cpu} (pc : s.rip = t.rip)
    (vs : s.ms = none) (vt : t.ms = none) :
    parentTrace (pointArgs stage) s = parentTrace (pointArgs stage) t := by
  cases stage
  all_goals simp (config := {decide := true}) [pointArgs,parentTrace,observes,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,addressArgument,X86.step,
    Cpu.stopped,vs,vt,Cpu.setReg,Cpu.setRip,pc]

private theorem point_data (a : Crypto.Baseline.Authority) (stage : Stage) (s : Cpu) :
    ECDH.X86_64.DataGrants a (pointArgs stage) s := by
  cases stage
  · exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  · exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  · exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  · exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem point_args_replay (stage : Stage) {base s a} (pc : s.rip = base + BitVec.ofNat 64 (pointOffset stage))
    (code : BoundCode base a s) (live : s.ms = none) :
    LinkedReplay (family base) a s (parentTrace (pointArgs stage) s)
      (runOps (pointArgs stage) s) := by
  have h := block_checked (point_bytes stage).2 (point_bytes stage).1
  exact fragment_replay h pc code.loaded code.rights (point_data a _ s) (point_effect_args _ s live).live

end Crypto.Secp256k1.Verify.X86_64
