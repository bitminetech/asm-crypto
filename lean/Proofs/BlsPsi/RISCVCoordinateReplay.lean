import Proofs.BlsPsi.RISCVCoordinateArgs

namespace Crypto.BlsPsi.RISCV64

open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay checkFragment fragment_replay)

def negSite (y : Bool) : Child := if y then .negY else .negX
def mulSite (y : Bool) : Child := if y then .mulY else .mulX
def negOffset (y : Bool) : Nat := if y then 152 else 106
def mulOffset (y : Bool) : Nat := if y then 160 else 114

def negPacket (y : Bool) := negateSetup y ++ [(negSite y).call]
def mulPacket (y : Bool) := multiplySetup y ++ [(mulSite y).call]

theorem multiplier_setup_replay {base : Addr} {c : Invocation base} {s : CPU}
    (ctx : Context c s) (pc : s.pc = base+72#64) :
    Replay riscvInstructions base s (observations multiplierSetup s) (runDecoded multiplierSetup s) :=
  fragment_replay multiplier_checked pc (ctx.mapped.loaded .wrapper) (ctx.mapped.grants .wrapper)
    (sized_phase_grants (⟨by simp,by simp⟩ : SizedWindows 400 [] [] s) (by decide +kernel))

theorem negate_dispatch {base : Addr} {c : Invocation base} {s : CPU} (y : Bool)
    (ctx : Context c s) (pc : s.pc = base+BitVec.ofNat 64 (negOffset y)) :
    Replay riscvInstructions base s (observations (negPacket y) s) (runDecoded (negPacket y) s) := by
  have code : checkFragment riscvInstructions (negOffset y) (negPacket y) = true := by cases y <;> decide +kernel
  have data : sizedPhaseChecked 400 [] [] (negPacket y) = true := by cases y <;> decide +kernel
  exact fragment_replay code pc (ctx.mapped.loaded .wrapper) (ctx.mapped.grants .wrapper)
    (sized_phase_grants (⟨by simp,by simp⟩ : SizedWindows 400 [] [] s) data)

theorem multiply_dispatch {base : Addr} {c : Invocation base} {s : CPU} (y : Bool)
    (ctx : Context c s) (pc : s.pc = base+BitVec.ofNat 64 (mulOffset y)) :
    Replay riscvInstructions base s (observations (mulPacket y) s) (runDecoded (mulPacket y) s) := by
  have code : checkFragment riscvInstructions (mulOffset y) (mulPacket y) = true := by cases y <;> decide +kernel
  have data : sizedPhaseChecked 400 [] [] (mulPacket y) = true := by cases y <;> decide +kernel
  exact fragment_replay code pc (ctx.mapped.loaded .wrapper) (ctx.mapped.grants .wrapper)
    (sized_phase_grants (⟨by simp,by simp⟩ : SizedWindows 400 [] [] s) data)

theorem negate_at_child {base : Addr} {s : CPU} (y : Bool)
    (pc : s.pc = base+BitVec.ofNat 64 (negOffset y)) :
    ChildEntry (negSite y) base (runDecoded (negateSetup y) s) (runDecoded (negPacket y) s) := by
  have a := negate_arguments s y
  rw [negPacket,Crypto.AES128CTR.RISCV64.run_append]
  apply child_entry
  rw [a.2.2.1,pc,BitVec.add_assoc]
  cases y <;> rfl

theorem multiply_at_child {base : Addr} {s : CPU} (y : Bool)
    (pc : s.pc = base+BitVec.ofNat 64 (mulOffset y)) :
    ChildEntry (mulSite y) base (runDecoded (multiplySetup y) s) (runDecoded (mulPacket y) s) := by
  have a := multiply_arguments s y
  rw [mulPacket,Crypto.AES128CTR.RISCV64.run_append]
  apply child_entry
  rw [a.2.2.2.1,pc,BitVec.add_assoc]
  cases y <;> rfl

end Crypto.BlsPsi.RISCV64
