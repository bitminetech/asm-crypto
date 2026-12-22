import Proofs.Secp256k1Sign.X86Blocks
import Proofs.Secp256k1Sign.X86Args
import Proofs.Secp256k1PointAffine.X86Arguments

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes)
open Crypto.P256.PointLoad.X86_64 (addressArgument moveArgument)
open Crypto.Secp256k1.PointAffine.X86_64 (withArgument move_state address_state)

open Crypto.X86_64.Linked (LinkedReplay)

set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

def pointArgs (mul : Bool) : List Instr :=
  if mul then
    [addressArgument .rdx .rsp 616 8,addressArgument .rsi .rsp 488 8,addressArgument .rdi .rsp 520 8]
  else [addressArgument .rdi .rsp 616 8,addressArgument .rsi .rsp 712 8]

def pointSite (mul : Bool) : Fin 16 := if mul then 5 else 6

def pointOffset (mul : Bool) : Nat := if mul then 1367 else 1396
def pointFirst (mul : Bool) : Nat := if mul then 260 else 264

theorem point_bytes (os) : ∀ mul : Bool,
    span os (pointFirst mul) (pointArgs mul).length = pointArgs mul ∧
    (pointOffset mul,pointFirst mul,(pointArgs mul).length) ∈ blocks := by
  cases os <;> decide +kernel

structure PointPrepared (mul : Bool) (s t : Cpu) : Prop where
  first : t.regs.get .rdi = s.regs.get .rsp + if mul then 520#64 else 616#64
  second : t.regs.get .rsi = s.regs.get .rsp + if mul then 488#64 else 712#64
  product : mul = true → t.regs.get .rdx = s.regs.get .rsp + 616#64
  pc : t.rip = s.rip + if mul then 24#64 else 16#64
  memory : t.mem = s.mem
  live : t.ms = none
  saved : ∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → t.regs.get r = s.regs.get r

theorem point_effect_args (mul : Bool) (s : Cpu) (live : s.ms = none) :
    PointPrepared mul s (runOps (pointArgs mul) s) := by
  cases mul <;> constructor
  all_goals try
    intro r a b c d
    have h0 := Ne.symm a
    have h1 := Ne.symm b
    have h2 := Ne.symm c
    have h3 := Ne.symm d
  all_goals simp (config := {decide := true}) [pointArgs,runOps,address_state,withArgument,
    Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc, *]

theorem point_args_public (mul : Bool) {s t : Cpu} (pc : s.rip = t.rip)
    (vs : s.ms = none) (vt : t.ms = none) :
    parentTrace (pointArgs mul) s = parentTrace (pointArgs mul) t := by
  cases mul
  all_goals simp (config := {decide := true}) [pointArgs,parentTrace,observes,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,addressArgument,X86.step,
    Cpu.stopped,vs,vt,Cpu.setReg,Cpu.setRip,pc]

private theorem point_data (a : Crypto.Baseline.Authority) (mul : Bool) (s : Cpu) :
    ECDH.X86_64.DataGrants a (pointArgs mul) s := by
  cases mul
  · exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  · exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem point_args_replay (mul : Bool) {os base s a} (pc : s.rip = base + BitVec.ofNat 64 (pointOffset mul))
    (code : BoundCode os base a s) (live : s.ms = none) :
    LinkedReplay (family os base) a s (parentTrace (pointArgs mul) s)
      (runOps (pointArgs mul) s) := by
  have h := block_checked os (point_bytes os mul).2 (point_bytes os mul).1
  exact fragment_replay h pc code.loaded code.rights (point_data a _ s) (point_effect_args _ s live).live

end Crypto.Secp256k1.Sign.X86_64
