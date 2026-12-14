import Proofs.BlsG1AddAffine.X86ADXReturn

set_option autoImplicit false
set_option maxRecDepth 9000

namespace Crypto.BlsG1AddAffine.X86_64.ADX

open X86
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModAdd.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)

theorem can_jump {base : Val} (c : Invocation base) {s : Cpu} {off : Nat}
    (pc : s.rip = base+BitVec.ofNat 64 off) (live : s.ms = none) (placed : Placed base s)
    (code : checkFragment off [jump off 0x67f] = true) :
    let next := {s with rip := base+0x67f#64}
    LinkedReplay (family base) c.authority s (wrapperEvents [jump off 0x67f] s) next ∧ Placed base next := by
  have address : s.rip+5#64+BitVec.ofInt 64 ((↑(0x67f : Nat) : Int)-(off : Int)-5) = base+0x67f#64 := by
    rw [pc,BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofInt_natCast,show 5#64 = BitVec.ofInt 64 5 from rfl]
    rw [← BitVec.ofInt_add,← BitVec.ofInt_add]
    have number : (off : Int) + (5 + ((↑(0x67f : Nat) : Int)-off-5)) = (↑(0x67f : Nat) : Int) := by omega
    rw [number]
    rfl
  have safe : canonical (base+0x67f#64) = true :=
    ((c.codeRights .wrapper).code 0x67f (by decide : 0x67f < byteLength x86ADXInstructions)).1
  have step : X86.step (jump off 0x67f) s = {s with rip := base+0x67f#64} := by
    unfold jump
    rw [step_jmp_rel _ live (by rwa [address]),address]
  have endLive : (Crypto.ChaCha20.X86_64.execute [jump off 0x67f] s).ms = none := by
    change (X86.step (jump off 0x67f) s).ms = none
    rw [step]
    exact live
  have allowed : DataGrants c.authority [jump off 0x67f] s := ⟨⟨[],rfl,by simp⟩,trivial⟩
  obtain ⟨_, run, _, rfl⟩ := wrapper_replay code pc (placed.images .wrapper) (c.codeRights .wrapper) allowed endLive
  change LinkedReplay (family base) c.authority s _ (X86.step (jump off 0x67f) s) at run
  rw [step] at run
  exact ⟨run,placed.after run c.codeRights⟩

end Crypto.BlsG1AddAffine.X86_64.ADX
